import ProtectedReduction

/-! # Expanding a marked row on a terminal triangle of N -/

namespace BK9.V3
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj]
    {S R Z T : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}
    {h j x u v : V}

/-- Input from the two possible protected geometries in XV §1. At a
protected high adjacent to a moving high all other neighbours are low. -/
def LoneHighContact (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) :=
  ∀ x ∈ protectedSet G S P, ∀ a b, HighAt G S a → (∀ Q ∈ P, a ∉ Q) →
    HighAt G S b → G.Adj x a → G.Adj x b → a = b

namespace ProtectedReduction
variable (p : ProtectedReduction G S P t m K R)
include p

theorem split_at (hx : x ∈ protectedSet G S P) (hu : HighAt K R u) (e : K.Adj x u) :
    G.Adj x u ∨ G.Adj (m x) u := by
  obtain ⟨ur,out,_⟩ := p.high_iff.mp hu
  obtain ⟨a,b,xa,ub,ab⟩ := (p.lifts.edge _ (p.marks hx) _ ur).mp e
  have eq := ub.resolve_right (fun g => out g.1)
  subst b
  rcases xa with rfl | ⟨_,rfl⟩
  · exact .inl ab
  · exact .inr ab

theorem moving_cannot_take_both (hx : x ∈ protectedSet G S P)
    (hh : HighAt K R h) (hj : HighAt K R j) (ne : h ≠ j) (miss : ¬ K.Adj h j)
    (gh : G.Adj (m x) h) (gj : G.Adj (m x) j) : False := by
  obtain ⟨hr,ho,ha⟩ := p.high_iff.mp hh
  obtain ⟨jr,jo,ja⟩ := p.high_iff.mp hj
  obtain ⟨_,mx,off⟩ := p.label _ hx
  exact miss ((p.unmarked hr jr ho jo).mpr
    (p.labels.outside _ _ _ ha ja mx (p.outside hh) (p.outside hj) off ne gh.symm gj.symm))

theorem tips (d : LowTriangle K R T h j) : HighAt K R h ∧ HighAt K R j := by
  classical
  obtain ⟨dh,dj,_⟩ := d.degrees p.critical (p.cap _ d.hx) (p.cap _ d.hy)
  exact ⟨⟨d.hx,dh⟩,⟨d.hy,dj⟩⟩

theorem split_tips (contact : LoneHighContact G S P) (d : LowTriangle K R T h j)
    (hx : x ∈ protectedSet G S P) (xt : x ∈ T) :
    (G.Adj x j ∧ G.Adj (m x) h) ∨ (G.Adj x h ∧ G.Adj (m x) j) := by
  obtain ⟨hh,hj⟩ := p.tips d
  rcases p.split_at hx hh (d.first _ xt).symm with a | a <;>
    rcases p.split_at hx hj (d.second _ xt).symm with b | b
  · exact (d.ne (contact _ hx _ _ (p.high_iff.mp hh).2.2 (p.outside hh)
      (p.high_iff.mp hj).2.2 a b)).elim
  · exact .inr ⟨a,b⟩
  · exact .inl ⟨b,a⟩
  · exact (p.moving_cannot_take_both hx hh hj d.ne d.missing a b).elim

theorem protected_other (contact : LoneHighContact G S P) (d : LowTriangle K R T h j)
    (hx : x ∈ protectedSet G S P) (xt : x ∈ T) (xj : G.Adj x j) :
    ∃ u ∈ T, u ∉ protectedSet G S P ∧ G.Adj x u := by
  let Z := protectedSet G S P
  obtain ⟨hh,hj⟩ := p.tips d
  have jr := hj.1
  have hi := (p.high_iff.mp hj).2.2
  have jmem : j ∈ tipContacts G Z m R x := mem_tipContacts.mpr ⟨jr,j,.inl rfl,xj⟩
  have size := (p.two_two hx).1
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((tipContacts G Z m R x).erase j).card by
    rw [card_erase_of_mem jmem,size]; decide)
  obtain ⟨nj,hu⟩ := mem_erase.mp hu
  obtain ⟨ur,a,ua,xa⟩ := mem_tipContacts.mp hu
  have seen (v) (hv : HighAt G S v) (xv : G.Adj x v) : v = j :=
    (contact _ hx _ _ hi (p.outside hj) hv xj xv).symm
  have unmarked : u ∉ Z := by
    intro uz
    have ah : HighAt G S a := by
      rcases ua with rfl | ⟨_,rfl⟩
      · exact (mem_protected.mp uz).1
      · exact (p.label _ uz).2.1
    have eq := seen _ ah xa
    exact nj (p.family.mark_unique ((p.support _).mp ur).2 ((p.support _).mp jr).2 ua (.inl eq))
  have ax := ua.resolve_right fun k => unmarked k.1
  subst a
  have edge : u ∈ anchors K R x := by
    rw [p.mark_contacts hx]
    exact mem_union_left _ hu
  have nx := (mem_anchors.mp edge).2.ne.symm
  rw [d.neighbors xt] at edge
  have inc := (mem_erase.mp edge).2
  have nh : u ≠ h := fun eq =>
    nj (seen _ (eq.symm ▸ (p.high_iff.mp hh).2.2) xa)
  have inT := ((mem_insert.mp inc).resolve_left nh)
  exact ⟨u,(mem_insert.mp inT).resolve_left nj,unmarked,xa⟩

end ProtectedReduction
end BK9.V3
