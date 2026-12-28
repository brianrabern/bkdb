import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The matching step in docs/PAIR_SLOTS.md. A ticket has two units of
charge. It may spend both at one clique or split them between two.
The local input records the counts after restricting to any subfamily
and retaining one representative per column type, omitting dummies. -/

namespace BK9.PairSlots
open Finset

/-- The pair counts for four positions. With a dummy, k counts the
nonzero column types. With four real positions, count all types,
including the zero column if present. -/
def Counts (s k n : ℕ) : Prop :=
  (1 ≤ s ∧ s ≤ 4 ∧ k ≤ s ∧
    (k = 0 ∨ k = 1 ∧ 3 ≤ n ∨ k = 2 ∧ 5 ≤ n ∨ k = 3 ∧ 6 ≤ n)) ∨
  (s = 4 ∧ (k = 1 ∨ k = 2 ∧ 3 ≤ n ∨ k = 3 ∧ 5 ≤ n ∨ k = 4 ∧ 6 ≤ n))

variable {T Q P : Type} [Fintype Q] [DecidableEq P]

/-- For the selected tickets at one clique, the total charge is covered by
contact counts on k representatives, each with at most 6-s contacts.
A constant column family exposes no pairs and receives no charge. -/
def Funded (cost n : ℕ) : Prop :=
  cost = 0 ∨ ∃ s k : ℕ, Counts s k n ∧ 3 ≤ n ∧ cost ≤ k * (6 - s)

/-- Charge all contributing components to the same representatives.
For each component the contact bound can use different representatives. -/
theorem of_contacts {D A : Type} (I : Finset D) (R : Finset A) (s n : ℕ)
    (load : D → ℕ) (contacts : D → A → ℕ)
    (types : Counts s #R n) (somePair : 3 ≤ n)
    (pay : ∀ i ∈ I, load i ≤ ∑ a ∈ R, contacts i a)
    (degree : ∀ a ∈ R, ∑ i ∈ I, contacts i a ≤ 6 - s) :
    Funded (∑ i ∈ I, load i) n := by
  refine Or.inr ⟨s,#R,types,somePair,?_⟩
  apply (sum_le_sum pay).trans
  rw [sum_comm]
  simpa only [sum_const, Nat.nsmul_eq_mul] using sum_le_sum degree

theorem capacity {c n : ℕ} (h : Funded c n) : 3*c ≤ 5*n := by
  rcases h with h | ⟨s,k,h,_,b⟩
  · omega
  have small : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by unfold Counts at h; omega
  unfold Counts at h
  rcases small with rfl | rfl | rfl | rfl | rfl <;> omega

variable (offer : T → Finset P) (home : P → Q) (charge : T → Q → ℕ)
    [DecidableEq Q]

def here (J : Finset T) (q : Q) := (J.biUnion offer).filter (fun p => home p = q)

theorem expansion (two : ∀ t, ∑ q, charge t q = 2)
    (bound : ∀ (J : Finset T) q, Funded (∑ t ∈ J, charge t q) #(here offer home J q))
    (J : Finset T) : 6 * #J ≤ 5 * #(J.biUnion offer) := by
  have h := sum_le_sum (s := (univ : Finset Q))
    (fun q _ => capacity (bound J q))
  rw [← mul_sum, ← mul_sum, sum_comm] at h
  have e : ∑ q, #(here offer home J q) = #(J.biUnion offer) := by
    unfold here
    exact card_eq_sum_card_fiberwise (f := home) (fun _ _ => mem_univ _) |>.symm
  simp only [two, e, sum_const, Nat.nsmul_eq_mul] at h
  omega

theorem assign (two : ∀ t, ∑ q, charge t q = 2)
    (bound : ∀ (J : Finset T) q, Funded (∑ t ∈ J, charge t q) #(here offer home J q)) :
    ∃ f : T → P, Function.Injective f ∧ ∀ t, f t ∈ offer t := by
  apply (all_card_le_biUnion_card_iff_exists_injective offer).mp
  intro J
  have := expansion offer home charge two bound J
  omega

#print axioms BK9.PairSlots.assign
end BK9.PairSlots
