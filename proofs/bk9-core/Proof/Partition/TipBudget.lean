import Partition.LowTips

/-! # A353 v2 V §3. Counted components meeting the remainder after two deletions -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {H W C S : Finset V} {a b : V}
  {U : Finset (Finset V)}

omit [DecidableRel G.Adj] in
theorem Witness.tip_cut (w : Witness G H J W) (ha : a ∈ W)
    (ca : degIn J W a ≤ 5) (cb : degIn J W b ≤ 5)
    (sub : W \ {a,b} ⊆ S) (counts : U ⊆ counted G S)
    (near : ∀ C ∈ U, ¬ Disjoint C (W \ {a,b})) : U.card ≤ 2 := by
  let T := W \ {a,b}
  let block (C : Finset V) := C ∩ T
  let cuts (C : Finset V) := cutEdges J (block C) (W \ block C)
  have many (C : Finset V) (hc : C ∈ U) : 4 ≤ (cuts C).card := by
    obtain ⟨v,vc,vt⟩ := not_disjoint_iff.mp (near C hc)
    have less : block C ⊂ W := by
      apply (ssubset_iff_of_subset (show block C ⊆ W from
        inter_subset_right.trans sdiff_subset)).mpr
      exact ⟨a,ha,fun hit => (mem_sdiff.mp (mem_inter.mp hit).2).2 (by simp)⟩
    unfold cuts
    rw [card_cutEdges]
    exact w.critical.cut_sdiff less ⟨v,mem_inter.mpr ⟨vc,vt⟩⟩
  have apart : (↑U : Set (Finset V)).PairwiseDisjoint cuts := by
    intro C hc D hd diff
    apply disjoint_left.mpr
    intro e he hf
    exact diff (counted_unique (counts hc) (counts hd)
      (mem_inter.mp (mem_cutEdges.mp he).1).1 (mem_inter.mp (mem_cutEdges.mp hf).1).1)
  have inc : U.biUnion cuts ⊆ cutEdges J W {a,b} := by
    intro e he
    obtain ⟨C,hc,hit⟩ := mem_biUnion.mp he
    obtain ⟨u,v,adj⟩ := mem_cutEdges.mp hit
    obtain ⟨uc,ut⟩ := mem_inter.mp u
    obtain ⟨vw,vn⟩ := mem_sdiff.mp v
    refine mem_cutEdges.mpr ⟨(mem_sdiff.mp ut).1,?_,adj⟩
    by_contra miss
    have vt : e.2 ∈ T := mem_sdiff.mpr ⟨vw,miss⟩
    exact vn (mem_inter.mpr ⟨(mem_counted.mp (counts hc)).2.2 _ uc _ (sub vt)
      (w.edges adj),vt⟩)
  have hi := card_le_card inc
  rw [card_biUnion apart, card_cutEdges, crossing] at hi
  have lo := sum_le_sum many
  rw [sum_const,smul_eq_mul] at lo
  by_cases same : a = b
  · subst a
    simp only [insert_eq_of_mem (mem_singleton_self _),sum_singleton] at hi
    omega
  rw [sum_insert (by simpa using same),sum_singleton] at hi
  omega

variable [Fintype V]

theorem Witness.tip_budget (w : Witness G H J W) (free : Free G H)
    (ha : a ∈ W) (hb : b ∈ W) (diff : a ≠ b) (miss : ¬ G.Adj a b)
    (ca : degIn J W a ≤ 5) (cb : degIn J W b ≤ 5)
    (sub : W \ {a,b} ⊆ S) (counts : U ⊆ counted G S)
    (near : ∀ C ∈ U, ¬ Disjoint C (W \ {a,b})) :
    U.card + 8 ≤ degIn J W a + degIn J W b := by
  have la := w.critical.min_degree ha
  have lb := w.critical.min_degree hb
  by_cases high : 10 ≤ degIn J W a + degIn J W b
  · have := w.tip_cut ha ca cb sub counts near
    omega
  have conn := w.tips_connected ha hb diff ca cb (by omega)
  rcases U.eq_empty_or_nonempty with empty | ⟨C,hc⟩
  · rw [empty,card_empty]; omega
  have mem (D : Finset V) (hd : D ∈ U) : W \ {a,b} ⊆ D :=
    conn_in_closed conn w.edges sub (mem_counted.mp (counts hd)).2.2 (near D hd)
  obtain ⟨v,_,vt⟩ := not_disjoint_iff.mp (near C hc)
  have one : U.card ≤ 1 := card_le_one.mpr fun A hA B hB =>
    counted_unique (counts hA) (counts hB) (mem A hA vt) (mem B hB vt)
  by_contra! bad
  exact w.low_tips free ha hb diff miss (by omega) (by omega)
    (mem_counted.mp (counts hc)).2.1 (mem C hc)

end BK9.V3.Partition
