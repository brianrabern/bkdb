import Separation

/-! # Potential vertices witnessed in different states

If a five F through a potential vertex has only one opposite occupant,
the vertex's label has at most three members outside F. This is the only
special-pair fact needed here.
-/

namespace ThreeEdges.Support.System
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : System V I} {K : Holds V}

/-- A label is represented by its carrier on the opposite side. -/
structure Labels (F : System V I) (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Holds V) (b : Bool) (D : V → Finset V) : Prop where
  own : ∀ x, F.Potential G K b x → x ∈ D x
  universal : ∀ x, F.Potential G K b x → ∀ v ∈ D x, v ≠ x → G.Adj x v
  support : ∀ x, F.Potential G K b x → ∀ s, F.current K s → F.free s b x →
    Release G (s b) x → anchors G (s (!b)) x ⊆ D x
  four : ∀ x, F.Potential G K b x → ∀ t, F.current K t → 4 ≤ (D x ∩ t (!b)).card
  exclusive : ∀ x y, F.Potential G K b x → F.Potential G K b y → D x ≠ D y →
    ∀ s, F.current K s → F.free s b x → Release G (s b) x →
      Disjoint (anchors G (s (!b)) x) (D y)
  special : ∀ s, F.current K s → ∀ x, F.free s b x → Release G (s b) x →
    ∀ Q, G.IsNClique 5 Q → x ∈ Q → (Q ∩ s (!b)).card = 1 → (D x \ Q).card ≤ 3

variable {b : Bool} {D : V → Finset V} {x y : V}
    (h : F.Local G) (lab : Labels F G K b D)

include h in
private theorem contacts {s : Sides V} {Q : Finset V} (cs : F.current K s)
    (rx : Release G (s b) x) (five : G.IsNClique 5 Q) (qx : x ∈ Q) :
    Q ∩ s (!b) ⊆ anchors G (s (!b)) x := by
  intro v hv
  obtain ⟨qv,m⟩ := mem_inter.mp hv
  exact mem_anchors.mpr ⟨m,five.isClique qx qv (fun e =>
    Finset.disjoint_left.mp ((h.state cs).2 b).1.disj rx.1 (e.symm ▸ m))⟩

include h lab in
private theorem two {s t : Sides V} (cs : F.current K s) (ct : F.current K t)
    (fx : F.free s b x) (rx : Release G (s b) x) (py : F.Potential G K b y)
    (ne : D x ≠ D y) {Q : Finset V} (five : G.IsNClique 5 Q) (qx : x ∈ Q)
    (miss : Disjoint (Q ∩ t (!b)) (D x)) :
    2 ≤ (Q ∩ s (!b)).card ∧ Disjoint (Q ∩ s (!b)) (D y) := by
  have px : F.Potential G K b x := ⟨s,cs,fx,rx⟩
  obtain ⟨p,fill⟩ := (h.state cs).2 b
  have sub := contacts h cs rx five qx
  refine ⟨?_,(lab.exclusive x y px py ne s cs fx rx).mono_left sub⟩
  obtain ⟨v,qv,out⟩ := not_subset.mp (fun inc => p.left _ inc five)
  have pos := card_pos.mpr (show (Q ∩ s (!b)).Nonempty from
    ⟨v,mem_inter.mpr ⟨qv,(fill v).resolve_left out⟩⟩)
  by_contra! small
  have few := lab.special s cs x fx rx Q five qx (by omega)
  have inc : D x ∩ t (!b) ⊆ D x \ Q := by
    intro u hu
    obtain ⟨a,c⟩ := mem_inter.mp hu
    exact mem_sdiff.mpr ⟨a,fun qu => Finset.disjoint_left.mp miss (mem_inter.mpr ⟨qu,c⟩) a⟩
  have := (lab.four x px t ct).trans (card_le_card inc)
  omega

include h lab in
theorem potential_iff (sep : F.Separated G K) (px : F.Potential G K b x)
    (py : F.Potential G K b y) (xy : x ≠ y) : G.Adj x y ↔ D x = D y := by
  refine ⟨?_,fun eq => lab.universal x px y (eq.symm ▸ lab.own y py) xy.symm⟩
  intro adj
  by_contra ne
  apply sep.potential b x y px py
  refine ⟨adj,?_⟩
  intro Q five qx qy
  obtain ⟨s,cs,fx,rx⟩ := px
  obtain ⟨t,ct,fy,ry⟩ := py
  have xs := (h.state cs).2 b
  have yt := (h.state ct).2 b
  have potx : F.Potential G K b x := ⟨s,cs,fx,rx⟩
  have poty : F.Potential G K b y := ⟨t,ct,fy,ry⟩
  have sub := contacts h ct ry five qy
  have off := (lab.exclusive y x poty potx (Ne.symm ne) t ct fy ry).mono_left sub
  obtain ⟨a,apart⟩ := two h lab cs ct fx rx poty ne five qx off
  have c := (two h lab ct cs fy ry potx (Ne.symm ne) five qy apart).1
  have dis := apart.mono_right (sub.trans (lab.support y poty t ct fy ry))
  have sub : (Q ∩ s (!b)) ∪ (Q ∩ t (!b)) ⊆ Q \ {x,y} := by
    intro v hv
    rcases mem_union.mp hv with m | m
    · refine mem_sdiff.mpr ⟨(mem_inter.mp m).1,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl | rfl)
      · exact Finset.disjoint_left.mp xs.1.disj rx.1 (mem_inter.mp m).2
      · exact Finset.disjoint_left.mp apart m (lab.own _ poty)
    · refine mem_sdiff.mpr ⟨(mem_inter.mp m).1,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl | rfl)
      · exact Finset.disjoint_left.mp off m (lab.own _ potx)
      · exact Finset.disjoint_left.mp yt.1.disj ry.1 (mem_inter.mp m).2
  have size := card_le_card sub
  rw [card_union_of_disjoint dis,card_sdiff_of_subset (insert_subset qx (singleton_subset_iff.mpr qy)),
    five.card_eq,card_pair xy] at size
  omega

#print axioms potential_iff
end ThreeEdges.Support.System
