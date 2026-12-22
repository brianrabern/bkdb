import MarkReduction

/-! # The two neighbours assigned to each tip at each mark -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel K.Adj] {S R Z : Finset V} {t : V → Finset V} {m : V → V}
    {x v a b : V}

/-- In N, neighbours reached by the original edges of one tip in M.
The neighbour may itself be the mark for another contracted display. -/
def tipContacts (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z : Finset V) (m : V → V) (R : Finset V) (a : V) :=
  R.filter fun v => G.Adj a v ∨ (v ∈ Z ∧ G.Adj a (m v))

omit [DecidableRel K.Adj] in
theorem mem_tipContacts :
    v ∈ tipContacts G Z m R a ↔ v ∈ R ∧ ∃ b, markRep Z m v b ∧ G.Adj a b := by
  simp only [tipContacts,mem_filter]
  exact and_congr_right fun _ => by
    constructor
    · rintro (e | ⟨hv,e⟩)
      · exact ⟨_,.inl rfl,e⟩
      · exact ⟨_,.inr ⟨hv,rfl⟩,e⟩
    · rintro ⟨b,(rfl | ⟨hv,rfl⟩),e⟩
      · exact .inl e
      · exact .inr ⟨hv,e⟩

namespace MarkReduction
variable (p : MarkReduction G S Z t m K R)
include p

theorem mark_contacts (hx : x ∈ Z) :
    anchors K R x = tipContacts G Z m R x ∪ tipContacts G Z m R (m x) := by
  ext u
  rw [mem_anchors,mem_union,mem_tipContacts,mem_tipContacts]
  constructor
  · rintro ⟨hu,e⟩
    obtain ⟨a,b,(rfl | ⟨_,rfl⟩),ub,ab⟩ := (p.lifts.edge _ (p.marks hx) _ hu).mp e
    · exact .inl ⟨hu,b,ub,ab⟩
    · exact .inr ⟨hu,b,ub,ab⟩
  · rintro (⟨hu,b,ub,ab⟩ | ⟨hu,b,ub,ab⟩)
    · exact ⟨hu,(p.lifts.edge _ (p.marks hx) _ hu).mpr ⟨_,_,.inl rfl,ub,ab⟩⟩
    · exact ⟨hu,(p.lifts.edge _ (p.marks hx) _ hu).mpr ⟨_,_,.inr ⟨hx,rfl⟩,ub,ab⟩⟩

theorem separate (hx : x ∈ Z) :
    Disjoint (tipContacts G Z m R x) (tipContacts G Z m R (m x)) := by
  apply Finset.disjoint_left.mpr
  intro v u w
  obtain ⟨hv,a,va,xa⟩ := mem_tipContacts.mp u
  obtain ⟨_,b,vb,xb⟩ := mem_tipContacts.mp w
  exact (p.family.terminal _ hx).ne (p.lifts.unique _ (p.marks hx) _ hv _ _ _ _
    (.inl rfl) va xa (.inr ⟨hx,rfl⟩) vb xb).1

theorem external (hx : x ∈ Z) (hv : v ∈ R) (diff : v ≠ x) (rep : markRep Z m v b) :
    b ∈ LowTriangle.rest S (t x) x (m x) := by
  rcases rep with rfl | ⟨vz,rfl⟩
  · obtain ⟨vs,sv⟩ := (p.support _).mp hv
    exact mem_sdiff.mpr ⟨vs,by simp only [mem_insert,not_or]; exact ⟨diff,sv _ hx⟩⟩
  · exact p.family.apart hx vz diff (mem_insert_of_mem (mem_insert_self ..))

theorem two_upper (hx : x ∈ Z) (xa : markRep Z m x a) :
    (tipContacts G Z m R a).card ≤ 2 := by
  classical
  let f (v : V) := if G.Adj a v then v else m v
  have witness (u) (hu : u ∈ tipContacts G Z m R a) :
      u ∈ R ∧ markRep Z m u (f u) ∧ G.Adj a (f u) := by
    obtain ⟨hr,e⟩ := mem_filter.mp hu
    refine ⟨hr,?_⟩
    unfold f
    split
    · exact ⟨.inl rfl,by assumption⟩
    · obtain ⟨z,g⟩ := e.resolve_left (by assumption)
      exact ⟨.inr ⟨z,rfl⟩,g⟩
  have inc : (tipContacts G Z m R a).image f ⊆ anchors G (LowTriangle.rest S (t x) x (m x)) a := by
    intro c hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    obtain ⟨hr,rep,e⟩ := witness u hu
    have adj := (p.lifts.edge _ (p.marks hx) _ hr).mpr ⟨_,_,xa,rep,e⟩
    exact mem_anchors.mpr ⟨p.external hx hr adj.ne.symm rep,e⟩
  have inj : Set.InjOn f ↑(tipContacts G Z m R a) := by
    intro i hi j hj eq
    obtain ⟨ir,ia,_⟩ := witness _ hi
    obtain ⟨jr,ja,_⟩ := witness _ hj
    exact p.family.mark_unique ((p.support _).mp ir).2 ((p.support _).mp jr).2 ia (eq.symm ▸ ja)
  have le := card_le_card inc
  rw [card_image_of_injOn inj] at le
  have d := p.family.terminal _ hx
  obtain ⟨_,_,dx,dy,_⟩ := d.degrees p.original (p.bound _ d.hx) (p.bound _ d.hy)
  rcases xa with rfl | ⟨_,rfl⟩
  · exact le.trans dx.le
  · exact le.trans dy.le

theorem two_two (hx : x ∈ Z) :
    (tipContacts G Z m R x).card = 2 ∧ (tipContacts G Z m R (m x)).card = 2 := by
  have eq := p.low _ hx
  rw [degIn,p.mark_contacts hx,card_union_of_disjoint (p.separate hx)] at eq
  have := p.two_upper hx (show markRep Z m x x from .inl rfl)
  have := p.two_upper hx (show markRep Z m x (m x) from .inr ⟨hx,rfl⟩)
  omega

end MarkReduction
end BK9.V3
