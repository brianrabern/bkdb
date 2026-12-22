import DensityMinimum

/-! # Potential estimates on finite vertex sets -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] [DecidableRel H.Adj] {S T : Finset V}

omit [DecidableEq V] in
theorem potential_degreeSum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    potential G S = 9 * (S.card : ℤ) - 2 * (degreeSum G S : ℤ) := by
  rw [potential, degreeSum, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_sum]
  ring

omit [DecidableEq V] in
/-- Larger induced edge sets have smaller potential. -/
theorem potential_mono_edges (S : Finset V)
    (edges : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → H.Adj u v) : potential H S ≤ potential G S := by
  unfold potential
  refine sum_le_sum ?_
  intro v hv
  have le : degIn G S v ≤ degIn H S v := card_le_card (by
    intro u hu
    obtain ⟨hu, e⟩ := mem_anchors.mp hu
    exact mem_anchors.mpr ⟨hu, edges v hv u hu e⟩)
  omega

theorem degIn_card {v : V} (hv : v ∈ S) : degIn G S v < S.card := by
  have sub : anchors G S v ⊆ S.erase v := by
    intro u hu
    obtain ⟨hu, e⟩ := mem_anchors.mp hu
    exact mem_erase.mpr ⟨e.ne.symm, hu⟩
  exact lt_of_le_of_lt (card_le_card sub) (card_lt_card (erase_ssubset hv))

theorem CriticalOn.order_ge (h : CriticalOn G S) : 5 ≤ S.card := by
  classical
  obtain ⟨v, hv⟩ := h.crit.nonempty
  exact lt_of_le_of_lt (h.min_degree hv) (degIn_card hv)

/-- The full clique gives the smallest possible potential at fixed order. -/
theorem potential_lower (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (S.card : ℤ) * (11 - 2 * S.card) ≤ potential G S := by
  calc
    _ = ∑ _v ∈ S, (11 - 2 * (S.card : ℤ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro v hv
      have := degIn_card (G := G) hv
      omega

theorem potential_small (G : SimpleGraph V) [DecidableRel G.Adj]
    (ne : S.Nonempty) (size : S.card ≤ 4) : 9 ≤ potential G S := by
  have pos := card_pos.mpr ne
  apply le_trans _ (potential_lower G S)
  interval_cases n : S.card <;> norm_num

/-- The number of edges between disjoint sets, counted from the second set. -/
def crossing (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :=
  ∑ v ∈ T, degIn G S v

omit [DecidableEq V] in
theorem crossing_comm (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossing G S T = crossing G T S := by
  simp only [crossing, degIn, anchors, card_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ =>
    if_congr (G.adj_comm y x) rfl rfl))

theorem potential_union (G : SimpleGraph V) [DecidableRel G.Adj] (dis : Disjoint S T) :
    potential G (S ∪ T) =
      potential G S + potential G T - 4 * (crossing G S T : ℤ) := by
  have sum : degreeSum G (S ∪ T) = degreeSum G S + crossing G T S +
      (crossing G S T + degreeSum G T) := by
    unfold degreeSum crossing
    rw [sum_union dis]
    simp only [degIn_union dis, sum_add_distrib]
  rw [crossing_comm G T S] at sum
  rw [potential_degreeSum, potential_degreeSum, potential_degreeSum,
      card_union_of_disjoint dis, sum]
  push_cast
  ring

theorem potential_erase (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : v ∈ S) :
    potential G (S.erase v) = potential G S - 9 + 4 * (degIn G S v : ℤ) := by
  have dis : Disjoint (S.erase v) ({v} : Finset V) := disjoint_singleton_right.mpr (notMem_erase v S)
  have join := potential_union G dis
  have one : potential G {v} = 9 := by simp [potential, degIn, anchors, filter_singleton]
  have cross : crossing G (S.erase v) {v} = degIn G S v := by
    simp only [crossing, sum_singleton, degIn, anchors, filter_erase]
    rw [erase_eq_of_notMem (fun h => (mem_filter.mp h).2.ne rfl)]
  rw [union_singleton, insert_erase hv, one, cross] at join
  omega

theorem DensityMinimum.erase_lower (m : DensityMinimum G S) {v : V} (hv : v ∈ S) :
    10 ≤ potential G (S.erase v) := by
  rw [potential_erase G hv]
  have := m.large
  have := m.critical.min_degree hv
  omega

end BK9.V3
