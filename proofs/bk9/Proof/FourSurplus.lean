import LinkedSpare

/-! # XIII §1. A four through a witness row has a second member in the witness

If all three other members are outside, they contribute three edges at
insertion. At most one lost counted component meets these three members.
The witness contacts already contribute at least four, giving a gain
of six, impossible at a primary partition.
-/
namespace BK9.V3.Partition.Witness
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] {H S B R : Finset V} {u v : V}
    (w : Witness G H J S) (mn : Primary G H B)
    (bound : G.degree u ≤ 9) (us : u ∈ S) (sub : R ⊆ H) (four : G.IsNClique 4 R) (ur : u ∈ R)
include w mn bound us sub four ur

theorem four_second : ∃ v ∈ R.erase u, v ∈ S := by
  classical
  by_contra! none
  let H' := H.erase u
  let U := anchors J S u ∪ R.erase u
  let near (C : Finset V) := ¬Disjoint C (R.erase u)
  have inside : U ⊆ H' := union_subset
    ((anchors_subset_erase J S u).trans (erase_subset_erase _ w.sub)) (erase_subset_erase _ sub)
  have atMost : ((lost G H' u).filter near).card ≤ 1 := by
    apply card_le_one.mpr
    intro C hc D hd
    obtain ⟨lc,c⟩ := mem_filter.mp hc
    obtain ⟨ld,d⟩ := mem_filter.mp hd
    have cc := (mem_sdiff.mp lc).1
    have dd := (mem_sdiff.mp ld).1
    obtain ⟨a,ac,ar⟩ := not_disjoint_iff.mp c
    obtain ⟨b,bd,br⟩ := not_disjoint_iff.mp d
    apply counted_unique cc dd ac
    by_cases ab : a = b
    · exact ab.symm ▸ bd
    exact (mem_counted.mp dd).2.2 _ bd _ (erase_subset_erase _ sub ar)
      (four.isClique (mem_of_mem_erase br) (mem_of_mem_erase ar) (Ne.symm ab))
  have far := far_bound (G := G) (x := u) inside ((lost G H' u).filter fun C => ¬ near C)
    (filter_subset _ _) (by
      intro C hc
      obtain ⟨hc,n⟩ := mem_filter.mp hc
      exact Finset.disjoint_union_right.mpr ⟨(w.remainder mn bound us
        (mem_sdiff.mp hc).1).mono_right (anchors_subset_erase J S u),not_not.mp n⟩)
  have hit : anchors G U u = U := by
    apply Subset.antisymm (filter_subset _ _)
    intro a ha
    exact mem_anchors.mpr ⟨ha,(mem_union.mp ha).elim (fun h => w.edges (mem_anchors.mp h).2)
      fun h => four.isClique ur (mem_of_mem_erase h) (mem_erase.mp h).1.symm⟩
  have dis : Disjoint (anchors J S u) (R.erase u) :=
    disjoint_left.mpr fun _ h k => none _ k (mem_anchors.mp h).1
  have size : 7 ≤ degIn G U u := by
    unfold degIn
    rw [hit]
    unfold U
    rw [card_union_of_disjoint dis,card_erase_of_mem ur,four.card_eq]
    have low : 4 ≤ (anchors J S u).card := w.critical.min_degree us
    omega
  have parts := card_filter_add_card_filter_not (s := lost G H' u) near
  have eq := balance G H' u
  have limit : cost G (insert u H') ≤ cost G H' + 5 := by
    unfold H'
    rw [insert_erase (w.sub us)]
    exact mn.saving (w.sub us)
  unfold cost at limit
  rw [edges_insert (show u ∉ H' from notMem_erase u H)] at limit
  omega

theorem four_extra (vr : v ∈ R) (vu : v ≠ u) (miss : v ∉ anchors J S u) :
    WitnessExtraContact G H J S u v := by
  obtain ⟨a,ha,haS⟩ := w.four_second mn bound us sub four ur
  refine ⟨sub vr,four.isClique ur vr vu.symm,miss,?_⟩
  by_cases h : v = a
  · exact .inl (h.symm ▸ haS)
  exact .inr ⟨a,mem_erase.mpr ⟨(mem_erase.mp ha).1,haS⟩,
    four.isClique vr (mem_of_mem_erase ha) h⟩

end BK9.V3.Partition.Witness
