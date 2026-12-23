import ThreeTipsDisplay

/-! A353 v2 XII §1. The budget for components meeting the remainder. -/

namespace BK9.V3.Partition.ThreeTips
open Finset

variable {V : Type} [DecidableEq V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {H B P W Y C D S : Finset V} {x : V} {U : Finset (Finset V)}

/-- If x is present then the occupied part is too big for a single node,
so sparsity gives deficit six and the high adds another incidence.
After discounting the three links at x, four tip incidences remain. -/
theorem Remainder.contacts (r : Remainder J W Y D x) (tree : Tree G C)
    (edges : J ≤ G) (sub : D ⊆ C) (ne : D.Nonempty) :
    4 ≤ (cutEdges J (D.erase x) Y).card := by
  rw [card_cutEdges,crossing_comm]
  have sum : (∑ u ∈ D, degIn J W u) ≤ incidences G D + crossing J Y D := by
    unfold incidences crossing
    rw [← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    rw [r.split hu]
    exact Nat.add_le_add_right (card_le_card (fun _ h =>
      mem_anchors.mpr ⟨(mem_anchors.mp h).1,edges (mem_anchors.mp h).2⟩)) _
  have min (u) (hu : u ∈ D) := r.crit.min_degree (mem_sdiff.mp (r.sub hu)).1
  obtain ⟨small,big⟩ := tree.sparse sub ne
  unfold crossing at *
  by_cases hx : x ∈ D
  · have hi : 5 ≤ D.card := by
      by_contra! no
      have last : EndPart J D D x x := fun _ _ _ h n => (n h).elim
      exact (r.rows Subset.rfl ne (by omega) last).2.1 hx
    have := big hi
    rw [← sum_erase_add _ (fun u => degIn J W u) hx,← sum_erase_add _ (fun u => degIn J Y u) hx,
      r.high] at sum
    have le : degIn J Y x ≤ Y.card := card_le_card (filter_subset ..)
    have := r.size
    have lo := sum_le_sum (s := D.erase x) (fun u hu => min u (mem_erase.mp hu).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at lo
    omega
  rw [erase_eq_of_notMem hx]
  have lo := sum_le_sum min
  rw [sum_const,smul_eq_mul] at lo
  omega

variable [Fintype V]
namespace Display
variable (d : Display G J H B P W Y x)
include d

theorem outside_count :
    (cutEdges J ((W \ Y).erase x) Y).card + 3 = crossing J W Y := by
  rw [card_cutEdges,crossing]
  have eq (y) (hy : y ∈ Y) : degIn J W y = degIn J ((W \ Y).erase x) y + 1 := by
    have row : anchors J W y = insert x (anchors J ((W \ Y).erase x) y) := by
      ext u
      simp only [mem_anchors,mem_insert,mem_erase,mem_sdiff]
      constructor
      · rintro ⟨uw,e⟩
        by_cases ux : u = x
        · exact .inl ux
        exact .inr ⟨⟨ux,uw,fun h => d.triple.indep _ hy _ h (d.w.edges e)⟩,e⟩
      rintro (rfl | h)
      · exact ⟨d.hx,d.link hy⟩
      exact ⟨h.1.2.1,h.2⟩
    rw [degIn,row,card_insert_of_notMem (fun h => notMem_erase _ _ (mem_anchors.mp h).1)]
    rfl
  unfold crossing
  rw [sum_congr (s₁ := Y) (s₂ := Y) rfl eq,sum_add_distrib,sum_const,smul_eq_mul,d.triple.size]

theorem near_cut (sub : W \ Y ⊆ S) (counts : U ⊆ counted G S)
    (near : ∀ C ∈ U, ¬ Disjoint C (W \ Y)) :
    4 * U.card + 3 ≤ crossing J W Y := by
  let cuts (C : Finset V) := cutEdges J ((C ∩ (W \ Y)).erase x) Y
  have many (C) (hc : C ∈ U) : 4 ≤ (cuts C).card := by
    obtain ⟨v,vc,vt⟩ := not_disjoint_iff.mp (near C hc)
    exact (d.remainder sub (counts hc)).contacts (mem_counted.mp (counts hc)).2.1
      d.w.edges inter_subset_left ⟨v,mem_inter.mpr ⟨vc,vt⟩⟩
  have apart : (↑U : Set (Finset V)).PairwiseDisjoint cuts := by
    intro C hc D hd diff
    apply disjoint_left.mpr
    intro e he hf
    exact diff (counted_unique (counts hc) (counts hd)
      (mem_inter.mp (mem_erase.mp (mem_cutEdges.mp he).1).2).1
      (mem_inter.mp (mem_erase.mp (mem_cutEdges.mp hf).1).2).1)
  have inc : U.biUnion cuts ⊆ cutEdges J ((W \ Y).erase x) Y := by
    intro e he
    obtain ⟨C,_,h⟩ := mem_biUnion.mp he
    obtain ⟨u,v,adj⟩ := mem_cutEdges.mp h
    exact mem_cutEdges.mpr ⟨erase_subset_erase x inter_subset_right u,v,adj⟩
  have hi := card_le_card inc
  rw [card_biUnion apart] at hi
  have lo := sum_le_sum many
  rw [sum_const,smul_eq_mul] at lo
  have := d.outside_count
  omega

/-- With r high tips the sum of their witness degrees is 12+r. -/
theorem near_budget (sub : W \ Y ⊆ S) (counts : U ⊆ counted G S)
    (near : ∀ C ∈ U, ¬ Disjoint C (W \ Y)) :
    U.card + 23 < 2 * crossing J W Y := by
  have k := d.near_cut sub counts near
  have min (y) (hy : y ∈ Y) := (d.degrees hy).1
  have lo := sum_le_sum min
  rw [sum_const,smul_eq_mul,d.triple.size] at lo
  unfold crossing at *
  by_cases more : 13 ≤ ∑ y ∈ Y, degIn J W y
  · omega
  have low : Y ⊆ lowPart J 4 W := by
    have eq := (sum_eq_sum_iff_of_le min).mp (by
      rw [sum_const,smul_eq_mul,d.triple.size];omega)
    exact fun y hy => mem_filter.mpr ⟨d.tips hy,(eq y hy).symm⟩
  have empty : U = ∅ := eq_empty_of_forall_notMem fun C hc =>
    near C hc (d.low_far sub (counts hc) low)
  rw [empty,card_empty]
  omega

end Display
end BK9.V3.Partition.ThreeTips
