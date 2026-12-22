import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma

/-!
# A346 §3. Rounding fractional loads to distinct positive slots

An edge pays at least one unit in pieces of size `1 / q`. A bin can receive at
most its capacity, measured in whole units. Only bins paid by an edge may
receive that edge. Capacities may vanish. In A346 take `q = 4`, with separate
bins for real and discard slots at each node.
-/

namespace BK9.V3.Slots

open Finset

variable {E B : Type*} [Fintype E]

section Rounding

variable [Fintype B]

/-- Bins with strictly positive contribution from this edge. -/
def support (w : E → B → ℕ) (e : E) : Finset B :=
  univ.filter fun b => 0 < w e b

/-- Count the contributions of any set of edges in both orders.
Each edge pays its entire contribution inside the union of its supports. -/
theorem hall_of_loads [DecidableEq B] (cap : B → ℕ) (w : E → B → ℕ)
    {q : ℕ} (hq : 0 < q)
    (pay : ∀ e, q ≤ ∑ b, w e b)
    (load : ∀ b, ∑ e, w e b ≤ cap b * q)
    (S : Finset E) :
    S.card ≤ ∑ b ∈ S.biUnion (support w), cap b := by
  let T := S.biUnion (support w)
  have restrict (e : E) (he : e ∈ S) : ∑ b ∈ T, w e b = ∑ b, w e b := by
    apply sum_subset (subset_univ _)
    intro b _ hb
    by_contra h
    exact hb (mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero h⟩⟩)
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    S.card * q = ∑ _e ∈ S, q := by simp
    _ ≤ ∑ e ∈ S, ∑ b ∈ T, w e b := sum_le_sum fun e he => by
      rw [restrict e he]
      exact pay e
    _ = ∑ b ∈ T, ∑ e ∈ S, w e b := sum_comm
    _ ≤ ∑ b ∈ T, cap b * q := sum_le_sum fun b _ =>
      (sum_le_sum_of_subset (subset_univ S)).trans (load b)
    _ = (∑ b ∈ T, cap b) * q := (sum_mul ..).symm

/-- Each bin `b` supplies precisely `cap b` individually numbered slots. -/
abbrev Slot (cap : B → ℕ) := Σ b, Fin (cap b)

/-- Hall on the actual slots. No Hall inequality is assumed. -/
theorem assign (cap : B → ℕ) (w : E → B → ℕ)
    {q : ℕ} (hq : 0 < q)
    (pay : ∀ e, q ≤ ∑ b, w e b)
    (load : ∀ b, ∑ e, w e b ≤ cap b * q) :
    ∃ f : E → Slot cap, Function.Injective f ∧ ∀ e, 0 < w e (f e).1 := by
  classical
  let copies (b : B) := (univ : Finset (Fin (cap b)))
  let choices (e : E) := (support w e).sigma copies
  have hall (S : Finset E) : S.card ≤ (S.biUnion choices).card := by
    have union : S.biUnion choices = (S.biUnion (support w)).sigma copies := by
      ext z
      simp [choices, copies]
    rw [union, card_sigma]
    simpa only [copies, card_univ, Fintype.card_fin] using hall_of_loads cap w hq pay load S
  obtain ⟨f, inj, hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  exact ⟨f, inj, fun e => (mem_filter.mp (mem_sigma.mp (hit e)).1).2⟩

/-- The normalization of A346 §3, with weights in quarters. -/
theorem assign_quarters (cap : B → ℕ) (w : E → B → ℕ)
    (pay : ∀ e, ∑ b, w e b = 4)
    (load : ∀ b, ∑ e, w e b ≤ 4 * cap b) :
    ∃ f : E → Slot cap, Function.Injective f ∧ ∀ e, 0 < w e (f e).1 := by
  apply assign cap w (by decide : 0 < 4) (fun e => (pay e).ge)
  intro b
  rw [Nat.mul_comm]
  exact load b

end Rounding

/-- Forgetting slot numbers still gives the required bound at each bin. -/
theorem count_assigned [DecidableEq B] {cap : B → ℕ} {f : E → Slot cap}
    (inj : Function.Injective f) (b : B) :
    (univ.filter fun e => (f e).1 = b).card ≤ cap b := by
  let copies (b : B) := (univ : Finset (Fin (cap b)))
  have size : (({b} : Finset B).sigma copies).card = cap b := by
    simp [card_sigma, copies]
  rw [← size]
  apply card_le_card_of_injOn f _ inj.injOn
  intro e he
  exact mem_sigma.mpr ⟨mem_singleton.mpr (mem_filter.mp he).2, mem_univ _⟩

end BK9.V3.Slots
