import ThreeTipsTwin

/-! A353 v2 VIII §4. At most one contact on a label, and the two-twin
transfer. No assumptions on the reference or the history. -/

namespace BK9.V3.Partition
open Finset Static Inactive Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R X : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

structure ReceiptTriple (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (q : Position V) (W : Finset V) (v : V) (X : Finset V) : Prop where
  size : X.card = 3
  each : ∀ x ∈ X, x ∈ highs J W ∧ ¬ UncountedPair G q x ∧ J.Adj v x ∧
    ¬ Completes G (anchors G q.B x) v

namespace ReceiptTriple
variable (e : ReceiptTriple G J q W v X) (s : WitnessGroups G J p q D W U T)
include e s

theorem label_bound (i R z) (lab : q.right i = some (R,z)) : (X ∩ R).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ax,ar⟩ := mem_inter.mp ha
  obtain ⟨bx,br⟩ := mem_inter.mp hb
  have c : Protected G q.flip i a R :=
    ⟨s.tied.filled.flip,s.high (e.each _ ax).1,⟨z,lab⟩,ar⟩
  by_contra ne
  exact c.mate_no_save s.min s.stable br (Ne.symm ne)
    ((s.high (e.each _ bx).1).saves s.min s.stable.primary.flip)

theorem eligible : Off q.right v ∨ 5 ≤ degIn G q.H v := by
  by_cases off : Off q.right v
  · exact .inl off
  unfold Off at off
  push Not at off
  obtain ⟨i,R,z,lab,vr⟩ := off
  have c := s.stable.right.label _ _ _ lab
  have sub : X ∪ R.erase v ⊆ anchors G q.H v := by
    refine union_subset (fun _ h => mem_anchors.mpr ⟨(s.high (e.each _ h).1).mem,
      s.witness.edges (e.each _ h).2.2.1⟩) ?_
    intro y hy
    obtain ⟨ne,yr⟩ := mem_erase.mp hy
    exact mem_anchors.mpr ⟨c.sub yr,c.four.isClique vr yr ne.symm⟩
  have le := (card_le_card (inter_subset_inter (Subset.refl X) (erase_subset v R))).trans
    (e.label_bound s i R z lab)
  have n := card_union_add_card_inter X (R.erase v)
  rw [e.size,card_erase_of_mem vr,c.four.card_eq] at n
  exact .inr (le_trans (by omega) (card_le_card sub))

theorem twin_contact (hv : v ∈ W) (hx : x ∈ X) (a : EdgeTwin G q x z) :
    PartialContact G q.B v z ∧ ∃ C ∈ counted G q.B, z ∈ C :=
  a.contact s.min s.tied (s.high (e.each _ hx).1) (s.full.sub hv)
    (s.witness.edges (e.each _ hx).2.2.1) (e.each _ hx).2.2.2

theorem transfer (hv : v ∈ W) (hx : x ∈ X) (a : EdgeTwin G q x z)
    (other : PartialContact G q.B v y) (diff : z ≠ y) : False := by
  obtain ⟨hit,count⟩ := e.twin_contact s hv hx a
  exact s.full.transfer s.min s.tied hv (e.eligible s) hit other diff count

theorem two_twins (hv : v ∈ W) (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y)
    (left : EdgeTwin G q x a) (right : EdgeTwin G q y b) : False :=
  e.transfer s hv hx left (e.twin_contact s hv hy right).1
    (left.distinct right s.min s.tied (s.high (e.each _ hx).1) (s.high (e.each _ hy).1) ne)

theorem remaining (hv : v ∈ W) (hx : x ∈ X) (a : EdgeTwin G q x z)
    (y) (hy : y ∈ X.erase x) : GroupStart G p q D y := by
  obtain ⟨ne,mem⟩ := mem_erase.mp hy
  by_contra no
  obtain ⟨b,right⟩ := s.nonstarter (e.each _ mem).1 (e.each _ mem).2.1 no
  exact e.two_twins s hv hx mem ne.symm a right

end ReceiptTriple
end BK9.V3.Partition
