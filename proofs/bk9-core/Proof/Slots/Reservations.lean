import Slots.Minimum

/-!
# A353 v2, XV §§2–3. Local reservation rules

The four sets below describe occurrences anywhere in the restricted family,
before any exclusions. Only their membership and disjointness properties
enter the local count. `eligible` overestimates possible matching endpoints.
-/

namespace BK9.V3.Slots

open Finset

variable {C : Type*} [DecidableEq C]

/-- XV §1, with the complete seven distinguished from an ordinary node.
`pool` is the set of candidates and `a` its occupancy on H. -/
structure Node (pool : Finset C) (a : ℕ) where
  seven : Bool
  sizes : (seven = true ∧ pool.card = 4 ∧ 1 ≤ a ∧ a ≤ 3) ∨
    (seven = false ∧ pool.card ≤ 4 ∧
      ((a = 1 ∧ 2 ≤ pool.card) ∨ (a = 2 ∧ 3 ≤ pool.card)))
  red : Finset C
  plain : Finset C
  strong : Finset C
  empty : Finset C
  red_sub : red ⊆ pool
  strong_sub : strong ⊆ red
  plain_sub : plain ⊆ pool \ red
  empty_sub : empty ⊆ pool \ red

namespace Node

variable {pool : Finset C} {a : ℕ} (P : Node pool a)

/-- Candidates not excluded from the moving matching by these local tests. -/
def eligible := (pool \ P.red) \ (P.plain ∪ P.empty)

def single : Prop := a = 2 ∧ P.plain.Nonempty ∧ P.red.Nonempty

def double : Prop := a = 3 ∧ 2 ≤ P.strong.card ∧ P.empty.Nonempty

/-- A special discard is contemplated only in the sole-red case at three
candidates, or at a full seven triggering the two-mark reservation. -/
def special : Prop := (P.single ∧ P.red.card = 1 ∧ pool.card = 3) ∨ P.double

/-- Every eligible endpoint is already reserved in this case. -/
def covered : Prop := P.single ∧ 2 ≤ P.red.card

theorem double_red (h : P.double) : 2 ≤ P.red.card :=
  h.2.1.trans (card_le_card P.strong_sub)

private theorem red_exists (h : P.double) : P.red.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (P.double_red h))

/-- Determined by the tests across the family. In the two-red case on a
full seven any one of the reds can be reserved. -/
noncomputable def reserve : Finset C := by
  classical
  exact if P.single then
    if 2 ≤ P.red.card then pool \ P.red else P.red
  else if h : P.double then
    if 3 ≤ P.red.card then pool \ P.red else {(P.red_exists h).choose}
  else ∅

/-- Real slots available after the reservation. -/
noncomputable def real := pool.card - a - P.reserve.card

theorem reserve_sub : P.reserve ⊆ pool := by
  classical
  unfold reserve
  split
  · split
    · exact sdiff_subset
    exact P.red_sub
  split
  · rename_i h
    split
    · exact sdiff_subset
    exact singleton_subset_iff.mpr (P.red_sub (P.red_exists h).choose_spec)
  exact empty_subset _

theorem covered_blocks (h : P.covered) : P.eligible ⊆ P.reserve := by
  classical
  simp only [reserve, ite_eq_left h.1, ite_eq_left h.2]
  exact sdiff_subset

/-- Any potential single-mark display has a reserved endpoint. -/
theorem single_blocks (ha : a = 2) {x y : C} (plain : x ∈ P.plain) (red : y ∈ P.red) :
    x ∈ P.reserve ∨ y ∈ P.reserve := by
  have hs : P.single := ⟨ha, ⟨_, plain⟩, ⟨_, red⟩⟩
  simp only [reserve, ite_eq_left hs]
  split
  · exact Or.inl (P.plain_sub plain)
  exact Or.inr red

/-- Any potential two-mark display has a reserved endpoint. -/
theorem double_blocks (ha : a = 3) {x y z : C} (empty : x ∈ P.empty)
    (sy : y ∈ P.strong) (sz : z ∈ P.strong) (ne : y ≠ z) :
    x ∈ P.reserve ∨ y ∈ P.reserve ∨ z ∈ P.reserve := by
  have sub : ({y,z} : Finset C) ⊆ P.strong := by
    intro c hc
    rcases mem_insert.mp hc with rfl | h
    · exact sy
    exact mem_singleton.mp h ▸ sz
  have hd : P.double := ⟨ha, by simpa [card_pair ne] using card_le_card sub, ⟨_, empty⟩⟩
  have ns : ¬ P.single := fun h => by have := h.1; omega
  simp only [reserve, ite_eq_right ns, dite_eq_left hd]
  split
  · exact Or.inl (P.empty_sub empty)
  rename_i h
  have pair : ({y,z} : Finset C) = P.red :=
    eq_of_subset_of_card_le (sub.trans P.strong_sub) (by rw [card_pair ne]; omega)
  have mem := (P.red_exists hd).choose_spec
  exact Or.inr (by
    simp only [mem_singleton]
    have hit : (P.red_exists hd).choose ∈ ({y,z} : Finset C) := pair.symm ▸ mem
    simpa [eq_comm] using hit)

theorem eligible_le : P.eligible.card ≤ pool.card :=
  card_le_card (Subset.trans sdiff_subset sdiff_subset)

private theorem eligible_lt_nonred (h : P.plain.Nonempty ∨ P.empty.Nonempty) :
    P.eligible.card < pool.card - P.red.card := by
  rw [← card_sdiff_of_subset P.red_sub]
  apply card_lt_card
  apply (ssubset_iff_of_subset sdiff_subset).mpr
  rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact ⟨x, P.plain_sub hx, fun hm => (mem_sdiff.mp hm).2 (mem_union_left _ hx)⟩
  exact ⟨x, P.empty_sub hx, fun hm => (mem_sdiff.mp hm).2 (mem_union_right _ hx)⟩

theorem single_count (hs : P.single) :
    P.eligible.card ≤ pool.card - 2 := by
  have := P.eligible_lt_nonred (Or.inl hs.2.1)
  have red := card_pos.mpr hs.2.2
  omega

theorem double_count (hd : P.double) : P.eligible.card ≤ 1 := by
  have := P.eligible_lt_nonred (Or.inr hd.2.2)
  have red := P.double_red hd
  have size := P.sizes
  omega

theorem special_count (h : P.special) : P.eligible.card ≤ 1 := by
  rcases h with ⟨hs, _, size⟩ | hd
  · have := P.single_count hs
    omega
  exact P.double_count hd

/-- The reservation always fits, even before considering any edges. -/
theorem reserve_bound : P.reserve.card ≤ pool.card - a := by
  have size := P.sizes
  have nonred := card_sdiff_of_subset P.red_sub
  unfold reserve
  split
  · rename_i hs
    have := hs.1
    split <;> omega
  split
  · rename_i hd
    have := hd.1
    split
    · omega
    rw [card_singleton]
    omega
  simp

theorem budget : P.reserve.card + P.real = pool.card - a := by
  unfold real
  have := P.reserve_bound
  omega

/-- Classification uses the moving degree before any removals. The sizes
in `Node` force a two with three candidates to be ordinary and a three to
be a full seven. -/
def exceptional (d : ℕ) : Prop :=
  P.special ∨ (a = 2 ∧ pool.card = 3 ∧ d = 3) ∨ (a = 3 ∧ 3 ≤ d)

noncomputable def kind (d : ℕ) : Kind := by
  classical
  exact if P.exceptional d then .exceptional
    else if P.seven = true ∧ a = 1 then .sevenOne else .half

theorem exceptional_iff (d : ℕ) : P.kind d = .exceptional ↔ P.exceptional d := by
  unfold kind
  split
  · exact iff_of_true rfl ‹_›
  split <;> simp_all

/-- Apart from no reservation and the two zero-degree rules, the only case
is one red, one plain and room for at most two moving endpoints. -/
private theorem remaining (d r : ℕ) (matching : d ≤ P.eligible.card) (le : r ≤ d)
    (remove : P.special ∨ P.covered → r = 0) :
    P.reserve.card = 0 ∨ (r = 0 ∧ (a = 2 ∨ a = 3)) ∨
      (a = 2 ∧ pool.card = 4 ∧ r ≤ 2 ∧ P.reserve.card = 1) := by
  by_cases hs : P.single
  · by_cases hr : 2 ≤ P.red.card
    · exact Or.inr (Or.inl ⟨remove (Or.inr ⟨hs, hr⟩), Or.inl hs.1⟩)
    have one : P.red.card = 1 := by have := card_pos.mpr hs.2.2; omega
    by_cases hc : pool.card = 3
    · exact Or.inr (Or.inl ⟨remove (Or.inl (Or.inl ⟨hs, one, hc⟩)), Or.inl hs.1⟩)
    have size := P.sizes
    have two := hs.1
    have count := P.single_count hs
    exact Or.inr (Or.inr ⟨two, by omega, by omega,
      by rw [reserve, ite_eq_left hs, ite_eq_right hr, one]⟩)
  by_cases hd : P.double
  · exact Or.inr (Or.inl ⟨remove (Or.inl (Or.inr hd)), Or.inr hd.1⟩)
  exact Or.inl (by simp [reserve, hs, hd])

/-- The exact tests required by `Diagram.Fits`, with d the original moving
degree and r the residual degree. -/
theorem fits (d r : ℕ) (matching : d ≤ P.eligible.card) (le : r ≤ d)
    (remove : P.special ∨ P.covered → r = 0) :
    match P.kind d with
    | .half => r ≤ 2 * P.real
    | .sevenOne => r ≤ 4 ∧ 3 ≤ P.real
    | .exceptional => r ≤ 4 ∧ (0 < r → 1 ≤ P.real) := by
  have cases := P.remaining d r matching le remove
  have size := P.sizes
  have orig := matching.trans P.eligible_le
  have budget := P.budget
  by_cases he : P.exceptional d
  · simp only [kind, ite_eq_left he]
    omega
  simp only [kind, ite_eq_right he]
  unfold exceptional at he
  by_cases hs : P.seven = true ∧ a = 1
  · simp only [ite_eq_left hs]
    have := hs.2
    rcases size with h | h
    · omega
    simp [hs.1] at h
  simp only [ite_eq_right hs]
  omega

end Node

end BK9.V3.Slots
