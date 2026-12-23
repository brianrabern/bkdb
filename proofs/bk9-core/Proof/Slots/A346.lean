import Slots.Assignment
import Mathlib.Data.Fintype.Sum

/-!
# The quarter rules in A346 §3

`E` indexes edges still requiring assignment after blocked edges, special
discards and exceptional–exceptional edges are removed. Orient each edge
with its exceptional endpoint on the left, if one exists. The same pair of
nodes may occur on many edges. A real bin is `Sum.inl x`, a discard bin is
`Sum.inr x`.
-/

namespace BK9.V3.Slots

open Finset

/-- `half` includes every nonexceptional node other than a seven with a one. -/
inductive Kind where
  | half | sevenOne | exceptional
  deriving DecidableEq

open Kind

/-- Residual incidences and real capacities after reservations. -/
structure Diagram (E N : Type*) where
  kind : N → Kind
  real : N → ℕ
  left : E → N
  right : E → N
  distinct : ∀ e, left e ≠ right e
  oriented : ∀ e, kind (right e) ≠ exceptional

namespace Diagram

variable {E N : Type*} (D : Diagram E N)

/-- Real slots are separate from the single discard allowed at each exceptional node. -/
def capacity : N ⊕ N → ℕ
  | .inl n => D.real n
  | .inr n => if D.kind n = exceptional then 1 else 0

def mayDiscard (e : E) : Prop :=
  D.kind (D.left e) = exceptional ∧ D.kind (D.right e) = half

instance (e : E) : Decidable (D.mayDiscard e) := by
  unfold mayDiscard
  infer_instance

variable [DecidableEq N]

/-- Weights in quarters on the left real, right real, and left discard bins. -/
def weight (e : E) (b : N ⊕ N) : ℕ :=
  (if b = .inl (D.left e) then
    (if D.kind (D.left e) = exceptional then 1 else 2) else 0) +
  (if b = .inl (D.right e) then
    (if D.kind (D.left e) = exceptional ∧ D.kind (D.right e) = sevenOne then 3 else 2)
    else 0) +
  (if b = .inr (D.left e) then (if D.mayDiscard e then 1 else 0) else 0)

/-- In particular neither a pair of nonexceptional nodes nor an edge against
a seven with a one can be assigned to a discard bin. -/
theorem positive_iff (e : E) (b : N ⊕ N) :
    0 < D.weight e b ↔
      b = .inl (D.left e) ∨ b = .inl (D.right e) ∨
        b = .inr (D.left e) ∧ D.mayDiscard e := by
  unfold weight
  split_ifs <;> simp_all

variable [Fintype N] in
theorem pay (e : E) : ∑ b, D.weight e b = 4 := by
  simp only [weight, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have hr := D.oriented e
  cases hl : D.kind (D.left e) <;> cases hk : D.kind (D.right e) <;>
    simp_all [mayDiscard]

variable [Fintype E]

/-- Residual degree, counting edges even if two have the same endpoints. -/
def degree (n : N) := (univ.filter fun e => n = D.left e ∨ n = D.right e).card

/-- Local degree and capacity tests. Special discards can leave an isolated
exceptional node with no real slot available. -/
def Fits : Prop := ∀ n, match D.kind n with
  | half => D.degree n ≤ 2 * D.real n
  | sevenOne => D.degree n ≤ 4 ∧ 3 ≤ D.real n
  | exceptional => D.degree n ≤ 4 ∧ (0 < D.degree n → 1 ≤ D.real n)

/-- Maximum payment to a real bin per incident edge. -/
def rate : Kind → ℕ
  | half => 2
  | sevenOne => 3
  | exceptional => 1

omit [Fintype E] in
theorem real_bound (e : E) (n : N) :
    D.weight e (.inl n) ≤
      if n = D.left e ∨ n = D.right e then rate (D.kind n) else 0 := by
  have hr := D.oriented e
  by_cases hl : n = D.left e
  · subst n
    cases h : D.kind (D.left e) <;> simp [weight, D.distinct e, h, rate]
  by_cases h : n = D.right e
  · subst n
    cases hk : D.kind (D.right e) <;> simp_all [weight, rate]
    split <;> decide
  simp [weight, h, hl]

omit [Fintype E] in
theorem discard_bound (e : E) (n : N) :
    D.weight e (.inr n) ≤
      if n = D.left e ∨ n = D.right e then D.capacity (.inr n) else 0 := by
  by_cases hl : n = D.left e
  · subst n
    by_cases hk : D.kind (D.left e) = exceptional
    · simp [weight, capacity, hk, mayDiscard]
      split <;> decide
    simp [weight, capacity, hk, mayDiscard]
  simp [weight, hl]

private theorem total_bound (b : N ⊕ N) (n : N) (k : ℕ)
    (h : ∀ e, D.weight e b ≤ if n = D.left e ∨ n = D.right e then k else 0) :
    ∑ e, D.weight e b ≤ D.degree n * k := by
  calc
    _ ≤ ∑ e, (if n = D.left e ∨ n = D.right e then k else 0) :=
      sum_le_sum fun e _ => h e
    _ = _ := by rw [← sum_filter]; simp [degree]

theorem load (fit : D.Fits) (b : N ⊕ N) : ∑ e, D.weight e b ≤ 4 * D.capacity b := by
  cases b with
  | inl n =>
    apply (D.total_bound _ n _ (fun e => D.real_bound e n)).trans
    have h := fit n
    cases hk : D.kind n <;> simp [hk, rate, capacity] at h ⊢ <;> omega
  | inr n =>
    apply (D.total_bound _ n _ (fun e => D.discard_bound e n)).trans
    have h := fit n
    cases hk : D.kind n <;> simp [hk, capacity] at h ⊢
    omega

variable [Fintype N]

/-- Whole distinct slots satisfying all the A346 eligibility restrictions. -/
theorem assign_edges (fit : D.Fits) :
    ∃ f : E → Slot D.capacity, Function.Injective f ∧
      (∀ e, (f e).1 = .inl (D.left e) ∨ (f e).1 = .inl (D.right e) ∨
        (f e).1 = .inr (D.left e) ∧ D.mayDiscard e) ∧
      (∀ n, (univ.filter fun e => (f e).1 = .inl n).card ≤ D.real n) ∧
      (∀ n, (univ.filter fun e => (f e).1 = .inr n).card ≤ 1) := by
  obtain ⟨f, inj, ok⟩ := assign_quarters D.capacity D.weight D.pay (D.load fit)
  refine ⟨f, inj, fun e => (D.positive_iff e _).mp (ok e), ?_, ?_⟩
  · exact fun n => count_assigned inj (.inl n)
  intro n
  apply (count_assigned inj (.inr n)).trans
  simp [capacity]
  split <;> decide

variable {C : Type*} [DecidableEq C]

/-- Project an integral assignment to forbidden candidates. Only the two
endpoint values of `candidate n e` are used. Reservations are retained.
Among the residual edges, each edge with two allowed endpoints is eligible
for discard and at most one such edge has any fixed left endpoint. -/
theorem forbid (fit : D.Fits) (reserved : N → Finset C) (candidate : N → E → C) :
    ∃ blocked : N → Finset C,
      (∀ n, reserved n ⊆ blocked n) ∧
      (∀ n, (blocked n).card ≤ (reserved n).card + D.real n) ∧
      (∀ n, ∀ c ∈ blocked n, c ∈ reserved n ∨
        ∃ e, (n = D.left e ∨ n = D.right e) ∧ candidate n e = c) ∧
      (∀ e, candidate (D.left e) e ∉ blocked (D.left e) →
        candidate (D.right e) e ∉ blocked (D.right e) → D.mayDiscard e) ∧
      (∀ n, (univ.filter fun e => D.left e = n ∧
        candidate (D.left e) e ∉ blocked (D.left e) ∧
        candidate (D.right e) e ∉ blocked (D.right e)).card ≤ 1) := by
  obtain ⟨f, _, legal, realBound, discardBound⟩ := D.assign_edges fit
  let uses (n : N) := univ.filter fun e => (f e).1 = .inl n
  let blocked (n : N) := reserved n ∪ (uses n).image (candidate n)
  have forbidden (n : N) (e : E) (h : (f e).1 = .inl n) :
      candidate n e ∈ blocked n :=
    mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have remains (e : E) (hl : candidate (D.left e) e ∉ blocked (D.left e))
      (hr : candidate (D.right e) e ∉ blocked (D.right e)) :
      (f e).1 = .inr (D.left e) ∧ D.mayDiscard e :=
    ((legal e).resolve_left fun h => hl (forbidden _ e h)).resolve_left
      fun h => hr (forbidden _ e h)
  refine ⟨blocked, fun _ => subset_union_left, ?_, ?_, fun e hl hr => (remains e hl hr).2, ?_⟩
  · intro n
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (realBound n)) _)
  · intro n c hc
    rcases mem_union.mp hc with h | h
    · exact Or.inl h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    have hf := (mem_filter.mp he).2
    have h := legal e
    rw [hf] at h
    exact Or.inr ⟨e, by simpa using h, rfl⟩
  intro n
  apply le_trans _ (discardBound n)
  apply card_le_card
  intro e he
  obtain ⟨_, hn, hl, hr⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_univ _, by rw [(remains e hl hr).1, hn]⟩

end Diagram

end BK9.V3.Slots
