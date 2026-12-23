import ChargeClasses

/-!
# Discharging estimate at k = 5, Claims 50–51

Scale the potential by three. Every sender transfers one unit to each of
its neighbours. The correction at a degree-four vertex of the pool is the
number of degree-five pool neighbours minus one. The degree-five pool
vertices absorb the total correction by the crossing bound.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}

namespace Charge

noncomputable def transfer (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℤ :=
  (degIn G (senders G S) v : ℤ) - (if v ∈ senders G S then (degIn G S v : ℤ) else 0)

noncomputable def correction (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℤ :=
  (if v ∈ pool G S 4 then (degIn G (pool G S 5) v : ℤ) - 1 else 0) -
  (if v ∈ pool G S 5 then 3 else 0)

theorem transfer_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, transfer G S v = 0 := by
  unfold transfer
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (senders_sub ..),
    sub_eq_zero]
  exact_mod_cast crossing_comm G (senders G S) S

variable (crit : CriticalOn G S)
    (unique : ∀ Q ⊆ S, Q.card = 4 → CliqueOn G Q → (Q.filter fun v => degIn G S v = 4).card ≤ 1)
    (covered : ∀ u ∈ S, ∀ v ∈ S, degIn G S u = 4 → degIn G S v = 4 → G.Adj u v →
      ∃ Q ⊆ S, Q.card = 4 ∧ CliqueOn G Q ∧ u ∈ Q)

include crit covered in
theorem correction_sum : ∑ v ∈ S, correction G S v ≤ 0 := by
  have bound := pool_bound crit covered
  rw [crossing_comm] at bound
  unfold correction
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, filter_mem_eq_inter, filter_mem_eq_inter,
    inter_eq_right.mpr (pool_sub ..), inter_eq_right.mpr (pool_sub ..),sum_sub_distrib,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_sum]
  unfold crossing at bound
  omega

include crit unique covered in
theorem vertex {v : V} (hv : v ∈ S) :
    3 * (9 - 2 * (degIn G S v : ℤ)) ≤ transfer G S v + correction G S v := by
  unfold transfer correction
  have min := crit.min_degree hv
  by_cases low : v ∈ pool G S 4
  · have four := (mem_pool.mp low).2.1
    have got := received_pool crit covered low
    have out : v ∉ pool G S 5 := fun h => by have := (mem_pool.mp h).2.1; omega
    have no : v ∉ senders G S := fun h => by have := (mem_senders.mp h).1.2; omega
    simp only [no,low,out,↓reduceIte]
    omega
  by_cases high : v ∈ pool G S 5
  · have five := (mem_pool.mp high).2.1
    have no : v ∉ senders G S := fun h => (mem_senders.mp h).2 high
    simp only [no,low,high,↓reduceIte]
    omega
  simp only [low,high,↓reduceIte]
  by_cases large : 6 ≤ degIn G S v
  · split <;> omega
  have four : InFour G S v := by
    by_contra no
    by_cases d : degIn G S v = 4
    · exact low (mem_pool.mpr ⟨hv,d,no⟩)
    · exact high (mem_pool.mpr ⟨hv,by omega,no⟩)
  obtain ⟨two,three⟩ := received_four crit unique four
  split
  · rename_i sent
    have := (mem_senders.mp sent).1.2
    omega
  · by_cases d : degIn G S v = 4
    · have := three d
      omega
    · omega

end Charge

/-- The two structural hypotheses are supplied separately by the density
minimality arguments. No degree cap is required. -/
theorem CriticalOn.discharging (crit : CriticalOn G S)
    (unique : ∀ Q ⊆ S, Q.card = 4 → CliqueOn G Q → (Q.filter fun v => degIn G S v = 4).card ≤ 1)
    (covered : ∀ u ∈ S, ∀ v ∈ S, degIn G S u = 4 → degIn G S v = 4 → G.Adj u v →
      ∃ Q ⊆ S, Q.card = 4 ∧ CliqueOn G Q ∧ u ∈ Q) :
    potential G S ≤ 0 := by
  have le : 3 * potential G S ≤ 0 := by
    rw [potential, mul_sum]
    apply le_trans (sum_le_sum (fun _ h => Charge.vertex crit unique covered h))
    rw [sum_add_distrib, Charge.transfer_sum, zero_add]
    exact Charge.correction_sum crit covered
  omega

end BK9.V3
