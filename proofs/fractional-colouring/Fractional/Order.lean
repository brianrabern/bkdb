import Fractional.Sampling

/-! # Exact first-place probabilities under a uniform total ordering -/

open Finset Equiv
noncomputable section

namespace FractionalNine

variable {V : Type} [Fintype V] [DecidableEq V]

private def uniformOrders (V : Type) [Fintype V] [DecidableEq V] : Law (Perm V) where
  mass _ := 1 / (Fintype.card (Perm V) : ℚ)
  pos _ := by positivity
  total := by
    have h : (Fintype.card (Perm V) : ℚ) ≠ 0 := by positivity
    simp [nsmul_eq_mul, h]

private def rankOf (i : Perm V) (x : V) : ℕ := (Fintype.equivFin V (i x)).val

omit [DecidableEq V] in
private theorem rank_inj (i : Perm V) : Function.Injective (rankOf i) :=
  fun _ _ e => i.injective ((Fintype.equivFin V).injective (Fin.ext e))

private def wins (A : Finset V) (i : Perm V) (x : V) : ℚ :=
  if ∀ y ∈ A, rankOf i x ≤ rankOf i y then 1 else 0

private theorem equal_chance (A : Finset V) (x y : V) (hx : x ∈ A) (hy : y ∈ A) :
    (uniformOrders V).avg (fun i => wins A i x) =
    (uniformOrders V).avg (fun i => wins A i y) := by
  have stable : ∀ z ∈ A, swap x y z ∈ A := by
    intro z hz
    by_cases a : z = x
    · rwa [a,swap_apply_left]
    by_cases b : z = y
    · rwa [b,swap_apply_right]
    rwa [swap_apply_of_ne_of_ne a b]
  unfold Law.avg
  rw [← Equiv.sum_comp (Equiv.mulRight (swap x y))
    (fun i => (uniformOrders V).mass i * wins A i x)]
  refine sum_congr rfl fun i _ => congrArg (fun a => (uniformOrders V).mass i * a) ?_
  change wins A (i * swap x y) x = wins A i y
  unfold wins
  simp only [rankOf, Equiv.Perm.mul_apply, swap_apply_left]
  apply if_congr _ rfl rfl
  constructor
  · intro h z hz
    simpa only [swap_apply_self] using h _ (stable z hz)
  · exact fun h z hz => h _ (stable z hz)

private theorem single_winner (A : Finset V) (ha : A.Nonempty) (i : Perm V) :
    (∑ x ∈ A, wins A i x) = 1 := by
  obtain ⟨x,hx,m⟩ := A.exists_min_image (rankOf i) ha
  rw [sum_eq_single_of_mem x hx]
  · exact ite_eq_left m
  · intro y hy ne
    exact ite_eq_right fun t => ne (rank_inj i (le_antisymm (t x hx) (m y hy)))

/-- A single finite law on injective ranks, with exact probabilities for all
choices of a distinguished vertex and a comparison set. -/
theorem ordering (V : Type) [Fintype V] [DecidableEq V] :
    ∃ (I : Type) (_ : Fintype I) (μ : Law I) (r : I → V → ℕ),
    (∀ i, Function.Injective (r i)) ∧ ∀ v : V, ∀ S : Finset V, v ∉ S →
    μ.avg (fun i => if ∀ x ∈ S, r i v < r i x then (1:ℚ) else 0) = 1/(S.card+1 : ℚ) := by
  refine ⟨Perm V, inferInstance, uniformOrders V, rankOf, rank_inj, ?_⟩
  intro v S hv
  let A := insert v S
  have h : v ∈ A := mem_insert_self ..
  let μ := uniformOrders V
  have first : (fun i : Perm V => if ∀ x ∈ S, rankOf i v < rankOf i x then (1:ℚ) else 0)
      = fun i => wins A i v := by
    funext i
    unfold wins
    apply if_congr _ rfl rfl
    constructor
    · intro a x hx
      rcases mem_insert.mp hx with rfl | hm
      · exact le_rfl
      · exact (a x hm).le
    · intro a x hx
      exact lt_of_le_of_ne (a x (mem_insert_of_mem hx)) fun e => hv ((rank_inj i e).symm ▸ hx)
  rw [first, eq_div_iff (by positivity),mul_comm]
  have total := μ.sum A (wins A)
  have hw : ∀ i : Perm V, (∑ x ∈ A, wins A i x) = 1 := single_winner A ⟨v,h⟩
  simp only [hw, Law.const] at total
  have eq : ∀ x ∈ A, μ.avg (fun i => wins A i x) = μ.avg (fun i => wins A i v) :=
    fun x hx => equal_chance A x v hx h
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul] at total
  simpa only [A,card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one] using total.symm

end FractionalNine
