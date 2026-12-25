import ChargeClasses

/-! # The cut between the two degree classes in the density proof

Put every high in a four and every vertex of degree at least six in U.
Count the U–D edges from both ends, where D is the complement of U.
See docs/WANG_LEAN.md for the comparison with Wang's density proof. -/

namespace BK9.V3
open Finset SimpleGraph Charge
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}

/-- The two structural hypotheses hold in a minimum failure of the density bound.
The extra term counts degree-five vertices outside all fours. -/
theorem CriticalOn.density_cut (crit : CriticalOn G S)
    (unique : ∀ Q ⊆ S, Q.card = 4 → CliqueOn G Q → (Q.filter fun v => degIn G S v = 4).card ≤ 1)
    (covered : ∀ u ∈ S, ∀ v ∈ S, degIn G S u = 4 → degIn G S v = 4 → G.Adj u v →
      ∃ Q ⊆ S, Q.card = 4 ∧ CliqueOn G Q ∧ u ∈ Q) :
    3 * potential G S + (pool G S 5).card ≤ 0 := by
  let U := senders G S
  let D := S \ U
  let A := pool G S 4
  let B := pool G S 5
  have ub : U ⊆ S := senders_sub ..
  have total : U ∪ D = S := union_sdiff_of_subset ub
  have dis : Disjoint U D := disjoint_sdiff
  have ab : A ⊆ D := fun v h => mem_sdiff.mpr ⟨(mem_pool.mp h).1, fun m => by
    have := (mem_pool.mp h).2.1
    have := (mem_senders.mp m).1.2
    omega⟩
  have bb : B ⊆ D := fun v h =>
    mem_sdiff.mpr ⟨(mem_pool.mp h).1,fun m => (mem_senders.mp m).2 h⟩
  have upper (v) (h : v ∈ U) :
      3 * (9 - 2 * (degIn G S v : ℤ)) + degIn G D v ≤ 0 := by
    obtain ⟨⟨s,d⟩,out⟩ := mem_senders.mp h
    have z := degIn_union (G := G) dis v
    rw [total] at z
    by_cases five : degIn G S v = 5
    · have f : InFour G S v := Classical.byContradiction fun n => out (mem_pool.mpr ⟨s,five,n⟩)
      have : 2 ≤ degIn G U v := (received_four crit unique f).1
      omega
    omega
  have lower (v) (h : v ∈ D) :
      3 * (9 - 2 * (degIn G S v : ℤ)) + (if v ∈ A then 1 else 0) +
        (if v ∈ B then 3 else 0) ≤
      (degIn G U v : ℤ) + (if v ∈ A then (degIn G B v : ℤ) else 0) := by
    obtain ⟨s,out⟩ := mem_sdiff.mp h
    by_cases b : v ∈ B
    · have := (mem_pool.mp b).2.1
      have a : v ∉ A := fun m => by have := (mem_pool.mp m).2.1; omega
      simp [b,a,this]
    have d : degIn G S v = 4 := by
      have := crit.min_degree s
      by_contra n
      exact out (mem_senders.mpr ⟨⟨s,by omega⟩,b⟩)
    by_cases a : v ∈ A
    · have : degIn G U v + degIn G B v = 4 := received_pool crit covered a
      simp only [a,b,↓reduceIte]; omega
    have f : InFour G S v := Classical.byContradiction fun n => a (mem_pool.mpr ⟨s,d,n⟩)
    have : 3 ≤ degIn G U v := (received_four crit unique f).2 d
    simp only [a,b,↓reduceIte]; omega
  have cap : crossing G B A ≤ A.card + 2 * B.card := by
    rw [crossing_comm]
    rcases B.eq_empty_or_nonempty with e|ne
    · simp [e,crossing]
    exact (crit.crossing_strict (pool_sub ..) (pool_sub ..) (fun _ h => (mem_pool.mp h).2.1)
      (fun _ h => (mem_pool.mp h).2.1) (.inl (fun _ h _ k adj =>
        pool_low_neighbor covered h (mem_pool.mp k).1 adj (mem_pool.mp k).2.1))
      (by have := card_pos.mpr ne; change 0 < A.card + B.card; omega)).le
  have up := sum_le_sum upper
  have lo := sum_le_sum lower
  rw [sum_add_distrib,sum_const_zero,← Nat.cast_sum] at up
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ab,
    inter_eq_right.mpr bb,sum_const,nsmul_eq_mul,← Nat.cast_sum] at lo
  have same := crossing_comm G U D
  unfold crossing at same cap
  unfold potential
  conv_lhs => lhs; rhs; arg 1; rw [← total]
  rw [sum_union dis,mul_add,mul_sum,mul_sum]
  change _ + (B.card : ℤ) ≤ 0
  omega

theorem CriticalOn.discharging (crit : CriticalOn G S)
    (unique : ∀ Q ⊆ S, Q.card = 4 → CliqueOn G Q → (Q.filter fun v => degIn G S v = 4).card ≤ 1)
    (covered : ∀ u ∈ S, ∀ v ∈ S, degIn G S u = 4 → degIn G S v = 4 → G.Adj u v →
      ∃ Q ⊆ S, Q.card = 4 ∧ CliqueOn G Q ∧ u ∈ Q) :
    potential G S ≤ 0 := by
  have := crit.density_cut unique covered
  omega

end BK9.V3
