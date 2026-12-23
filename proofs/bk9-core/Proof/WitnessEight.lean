import WitnessReduction
import Partition.Exit

/-! # A high in a filled primary witness is on no ambient eight -/

namespace BK9.V3.Partition
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    {S E B H : Finset V} {P : Finset (Finset V)} {x : V}

omit [Fintype V] [DecidableRel G.Adj] in
theorem Free.inter_eight (free : Free G H) (eight : G.IsNClique 8 E) : (E ∩ H).card ≤ 4 := by
  by_contra! big
  obtain ⟨Q,sub,size⟩ := exists_subset_card_eq (by omega : 5 ≤ (E ∩ H).card)
  exact free Q (sub.trans inter_subset_right) ⟨fun a ha b hb n =>
    eight.isClique (mem_inter.mp (sub ha)).1 (mem_inter.mp (sub hb)).1 n,size⟩

theorem Witness.no_high_eight (w : Witness G H J S) (m : Reverse.Minimum G)
    (h : Primary G H B) (fill : Filled H B) (lab : HighLabels J S P)
    (ore : FiveOreOn J S) (hx : HighAt J S x) (xe : x ∈ E) (eight : G.IsNClique 8 E) :
    False := by
  have eq : E = E ∩ H ∪ E ∩ B := by
    ext v
    simp only [mem_union,mem_inter,← and_or_left,fill v,and_true]
  have size : (E ∩ H).card = 4 := by
    have l := h.left.inter_eight eight
    have r := h.right.inter_eight eight
    have full := eight.card_eq
    have le := card_union_le (E ∩ H) (E ∩ B)
    rw [← eq] at le
    omega
  have cl : CliqueOn G (E ∩ H) :=
    fun _ ha _ hb ne => eight.isClique (mem_inter.mp ha).1 (mem_inter.mp hb).1 ne
  have xq := mem_inter.mpr ⟨xe,w.sub hx.1⟩
  have sub : E ∩ H ⊆ S := by
    intro v hv
    by_cases same : x = v
    · exact same ▸ hx.1
    have adj : v ∈ anchors G H x := mem_anchors.mpr ⟨(mem_inter.mp hv).2,cl _ xq _ hv same⟩
    rw [← (w.saturated h (m.degree_le x) hx.1 hx.2.ge).2.2.1] at adj
    exact (mem_anchors.mp adj).1
  apply w.no_eight_group h m.degree_le lab ore sub size cl ⟨x,xq,hx⟩
  intro v hv
  obtain ⟨vs,out⟩ := mem_sdiff.mp hv
  have ve : v ∉ E := fun e => out (mem_inter.mpr ⟨e,w.sub vs⟩)
  exact (degIn_mono inter_subset_left v).trans (m.childMinimal.degIn_eight_le_one E eight v ve)

end BK9.V3.Partition
