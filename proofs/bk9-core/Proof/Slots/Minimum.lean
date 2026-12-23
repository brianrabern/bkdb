import Slots.A346
import Mathlib.Data.Finset.Max

/-!
# A346 §3. One minimum over the restricted family

A state records all candidates on H at each node, including lows. The high
predicate may mean "high in some witness of this state". The exchange
hypothesis changes the occupied sets only, with no assertion about the
new highs or the value of the objective.
-/

namespace BK9.V3.Slots

open Finset

variable {S N C E : Type*} [DecidableEq C]

/-- Fixed candidate pools in a family of states closed under exchanges at
moving highs. Candidates are indexed locally at their node. -/
structure Family (S N C : Type*) [DecidableEq C] where
  pool : N → Finset C
  occupancy : N → ℕ
  occupied : S → N → Finset C
  high : S → N → C → Prop
  within : ∀ s n, occupied s n ⊆ pool n
  size : ∀ s n, (occupied s n).card = occupancy n
  high_mem : ∀ s n x, high s n x → x ∈ occupied s n
  exchange : ∀ s n x y, high s n x → y ∈ pool n → y ∉ occupied s n →
    ∃ t, occupied t n = insert y ((occupied s n).erase x) ∧
      ∀ m, m ≠ n → occupied t m = occupied s m

namespace Family

variable (F : Family S N C) (blocked : N → Finset C)

/-- A blocked occupant is counted twice in the sum of the two cardinalities.
Consequently their union cannot exhaust the candidate pool. -/
theorem replacement (s : S) (n : N) (x : C)
    (budget : (blocked n).card ≤ (F.pool n).card - F.occupancy n)
    (hx : x ∈ F.occupied s n) (hb : x ∈ blocked n) :
    ∃ y ∈ F.pool n, y ∉ F.occupied s n ∧ y ∉ blocked n := by
  have fit := card_le_card (F.within s n)
  have size := F.size s n
  have pos : 0 < (F.occupied s n ∩ blocked n).card :=
    card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, hb⟩⟩
  have total := card_union_add_card_inter (F.occupied s n) (blocked n)
  have lt : (F.occupied s n ∪ blocked n).card < (F.pool n).card := by omega
  obtain ⟨y, hy, avoid⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨y, hy, fun ho => avoid (mem_union_left _ ho), fun h => avoid (mem_union_right _ h)⟩

variable [Fintype N]

/-- The objective counts *every* blocked candidate on H, including lows. -/
def score (s : S) := ∑ n, (F.occupied s n ∩ blocked n).card

/-- The exchange loses exactly one blocked occupant and gains none. -/
theorem exchange_decreases (s : S) (n : N) (x y : C)
    (high : F.high s n x) (hb : x ∈ blocked n)
    (hy : y ∈ F.pool n) (free : y ∉ F.occupied s n) (allowed : y ∉ blocked n) :
    ∃ t, F.score blocked t + 1 = F.score blocked s := by
  classical
  obtain ⟨t, swap, same⟩ := F.exchange s n x y high hy free
  have local_drop : (F.occupied t n ∩ blocked n).card + 1 =
      (F.occupied s n ∩ blocked n).card := by
    rw [swap, insert_inter_of_notMem allowed, erase_inter]
    exact card_erase_add_one (mem_inter.mpr ⟨F.high_mem s n x high, hb⟩)
  have rest : ∑ m ∈ univ.erase n, (F.occupied t m ∩ blocked m).card =
      ∑ m ∈ univ.erase n, (F.occupied s m ∩ blocked m).card := by
    apply sum_congr rfl
    intro m hm
    rw [same m (mem_erase.mp hm).1]
  refine ⟨t, ?_⟩
  unfold score
  rw [← sum_erase_add _ _ (mem_univ n), Nat.add_assoc, local_drop, rest,
    sum_erase_add _ _ (mem_univ n)]

/-- Every minimum works for all highs in the same state. No claim is made
about a blocked low at that minimum. -/
theorem minimum_safe
    (budget : ∀ n, (blocked n).card ≤ (F.pool n).card - F.occupancy n)
    (s : S) (minimum : ∀ t, F.score blocked s ≤ F.score blocked t) :
    ∀ n x, F.high s n x → x ∉ blocked n := by
  intro n x high hb
  obtain ⟨y, hy, free, allowed⟩ :=
    F.replacement blocked s n x (budget n) (F.high_mem s n x high) hb
  obtain ⟨t, drop⟩ := F.exchange_decreases blocked s n x y high hb hy free allowed
  have := minimum t
  omega

theorem safe_minimum [Fintype S] [Nonempty S]
    (budget : ∀ n, (blocked n).card ≤ (F.pool n).card - F.occupancy n) :
    ∃ s, (∀ t, F.score blocked s ≤ F.score blocked t) ∧
      ∀ n x, F.high s n x → x ∉ blocked n := by
  obtain ⟨s, _, h⟩ := exists_min_image univ (F.score blocked) univ_nonempty
  have minimum : ∀ t, F.score blocked s ≤ F.score blocked t := fun t => h t (mem_univ _)
  exact ⟨s, minimum, F.minimum_safe blocked budget s minimum⟩

end Family

namespace Diagram

variable (D : Diagram E N) (F : Family S N C)

/-- Both endpoint candidates are high at the same state. -/
def bothHigh (candidate : N → E → C) (s : S) (e : E) : Prop :=
  F.high s (D.left e) (candidate (D.left e) e) ∧
    F.high s (D.right e) (candidate (D.right e) e)

variable [DecidableEq N] [Fintype N] [Fintype E] [Fintype S] [Nonempty S]

/-- Fix the assignment and reservations first, then choose a single minimum.
Every residual edge with two high ends must be eligible for discard, and
two distinct such edges cannot have the same exceptional endpoint. -/
theorem common_minimum (fit : D.Fits) (reserved : N → Finset C) (candidate : N → E → C)
    (reservations : ∀ n, reserved n ⊆ F.pool n)
    (endpoints : ∀ n e, n = D.left e ∨ n = D.right e → candidate n e ∈ F.pool n)
    (budget : ∀ n, (reserved n).card + D.real n ≤ (F.pool n).card - F.occupancy n) :
    ∃ blocked : N → Finset C,
      (∀ n, reserved n ⊆ blocked n) ∧
      (∀ n, blocked n ⊆ F.pool n) ∧
      (∀ n, (blocked n).card ≤ (reserved n).card + D.real n) ∧
      ∃ s, (∀ t, F.score blocked s ≤ F.score blocked t) ∧
        (∀ n x, F.high s n x → x ∉ blocked n) ∧
        (∀ e, D.bothHigh F candidate s e → D.mayDiscard e) ∧
        (∀ e d, D.bothHigh F candidate s e → D.bothHigh F candidate s d →
          D.left e = D.left d → e = d) := by
  obtain ⟨blocked, keep, bound, origin, eligible, one⟩ := D.forbid fit reserved candidate
  have within (n : N) : blocked n ⊆ F.pool n := by
    intro c hc
    rcases origin n c hc with hr | ⟨e, incidence, rfl⟩
    · exact reservations n hr
    exact endpoints n e incidence
  obtain ⟨s, minimum, safe⟩ :=
    F.safe_minimum blocked (fun n => (bound n).trans (budget n))
  have allowed (e : E) (h : D.bothHigh F candidate s e) :
      candidate (D.left e) e ∉ blocked (D.left e) ∧
      candidate (D.right e) e ∉ blocked (D.right e) :=
    ⟨safe _ _ h.1, safe _ _ h.2⟩
  refine ⟨blocked, keep, within, bound, s, minimum, safe, ?_, ?_⟩
  · exact fun e he => eligible e (allowed e he).1 (allowed e he).2
  intro e d he hd same
  exact card_le_one.mp (one (D.left d))
    e (mem_filter.mpr ⟨mem_univ _, same, allowed e he⟩)
    d (mem_filter.mpr ⟨mem_univ _, rfl, allowed d hd⟩)

end Diagram

end BK9.V3.Slots
