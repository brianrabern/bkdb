import Slots.Realization

/-!
# A353 v2 VIII §5, XIII §1 and XV §1. Candidate pools and exchanges

At one moving activation per index the carrier contains the reference
four and the options. Its current B side has size four. All later exchanges
are actual substitutions in the H side. Occupancies in the reached family
are derived from these changes rather than supplied vertex counts.
-/

namespace BK9.V3.Slots

open Finset

variable {V S N : Type*} [DecidableEq V]

/-- Data of a node at a moving activation. A complete seven uses all four
reference positions. The ordinary carrier has at most six vertices. -/
structure Site (V : Type*) where
  carrier : Finset V
  reference : Finset V
  options : Finset V
  seven : Bool
  four : reference.card = 4
  ref_sub : reference ⊆ carrier
  opt_sub : options ⊆ carrier
  order : carrier.card ≤ if seven then 7 else 6
  complete : seven = true → reference ⊆ options

namespace Site

variable (P : Site V)

/-- The joint-reference B options. -/
def pool := P.reference ∩ P.options

/-- Local data used only at the selected activation. At occupancy one only
one of two alternatives can come from reference H. At occupancy two use
the five options from the designation argument of VIII §5. -/
structure Activation (H : Finset V) : Prop where
  high_present : (P.pool ∩ H).Nonempty
  current_four : (P.carrier \ H).card = 4
  alternatives : P.seven = false → (P.pool ∩ H).card = 1 →
    2 ≤ (P.options \ H).card ∧ ((P.options \ H) \ P.reference).card ≤ 1
  five : P.seven = false → (P.pool ∩ H).card = 2 → 5 ≤ P.options.card

theorem upper : P.pool.card ≤ 4 := by
  rw [← P.four]
  exact card_le_card inter_subset_left

theorem one_lower (H : Finset V) (h : P.Activation H) (ordinary : P.seven = false)
    (one : (P.pool ∩ H).card = 1) : 2 ≤ P.pool.card := by
  obtain ⟨two, outside⟩ := h.alternatives ordinary one
  have lt : ((P.options \ H) \ P.reference).card < (P.options \ H).card := by omega
  obtain ⟨y, hy, fresh⟩ := exists_mem_notMem_of_card_lt_card lt
  have ref : y ∈ P.reference := by
    by_contra hnot
    exact fresh (mem_sdiff.mpr ⟨hy, hnot⟩)
  have member : y ∈ P.pool \ H :=
    mem_sdiff.mpr ⟨mem_inter.mpr ⟨ref, (mem_sdiff.mp hy).1⟩, (mem_sdiff.mp hy).2⟩
  have pos := card_pos.mpr (show (P.pool \ H).Nonempty from ⟨y, member⟩)
  have := card_sdiff_add_card_inter P.pool H
  omega

theorem two_lower (H : Finset V) (h : P.Activation H) (ordinary : P.seven = false)
    (two : (P.pool ∩ H).card = 2) : 3 ≤ P.pool.card := by
  have size := P.order
  simp [ordinary] at size
  have opts := h.five ordinary two
  have ref := P.four
  have sub := card_le_card (union_subset P.ref_sub P.opt_sub)
  have count := card_union_add_card_inter P.reference P.options
  unfold pool
  omega

/-- XV §1 pool sizes from a single activation, before transport. -/
theorem sizes (H : Finset V) (h : P.Activation H) :
    (P.seven = true ∧ P.pool.card = 4 ∧ 1 ≤ (P.pool ∩ H).card ∧ (P.pool ∩ H).card ≤ 3) ∨
    (P.seven = false ∧ P.pool.card ≤ 4 ∧
      (((P.pool ∩ H).card = 1 ∧ 2 ≤ P.pool.card) ∨
       ((P.pool ∩ H).card = 2 ∧ 3 ≤ P.pool.card))) := by
  have pos := card_pos.mpr h.high_present
  have count := card_sdiff_add_card_inter P.carrier H
  have four := h.current_four
  have sub : P.pool ∩ H ⊆ P.carrier ∩ H :=
    inter_subset_inter (Subset.trans inter_subset_left P.ref_sub) (Subset.refl _)
  have bound := card_le_card sub
  have size := P.order
  cases seven : P.seven with
  | true =>
    simp [seven] at size
    exact Or.inl ⟨rfl, by rw [pool, inter_eq_left.mpr (P.complete seven), P.four], pos, by omega⟩
  | false =>
    simp [seven] at size
    refine Or.inr ⟨rfl, P.upper, ?_⟩
    by_cases one : (P.pool ∩ H).card = 1
    · exact Or.inl ⟨one, P.one_lower H h seven one⟩
    have two : (P.pool ∩ H).card = 2 := by omega
    exact Or.inr ⟨two, P.two_lower H h seven two⟩

end Site

/-- A change of sides by two candidates of the same index. -/
def Swaps (site : N → Site V) (H : S → Finset V) (s t : S) : Prop :=
  ∃ n x y, x ∈ (site n).pool ∩ H s ∧ y ∈ (site n).pool \ H s ∧
    H t = insert y ((H s).erase x)

/-- State data before the common choice. The root is the fixed maximum,
which may differ from the joint reference defining the candidate pools. -/
structure Restriction (S N V : Type*) [DecidableEq V] where
  site : N → Site V
  separate : ∀ n m, n ≠ m → Disjoint (site n).reference (site m).reference
  H : S → Finset V
  moving : S → V → Prop
  high_mem : ∀ s x, moving s x → x ∈ H s
  active : N → S
  activation : ∀ n, (site n).Activation (H (active n))
  root : S
  reached : ∀ s, Relation.ReflTransGen (Swaps site H) root s
  release : ∀ s n x y, moving s x → x ∈ (site n).pool → y ∈ (site n).pool →
    y ∉ H s → ∃ t, H t = insert y ((H s).erase x)

namespace Restriction

variable (R : Restriction S N V)

def occupied (s : S) (n : N) := (R.site n).pool ∩ R.H s

theorem disjoint {n m : N} (ne : n ≠ m) :
    Disjoint (R.site n).pool (R.site m).pool :=
  (R.separate n m ne).mono inter_subset_left inter_subset_left

theorem swap_sets {s t : S} {n : N} {x y : V}
    (hx : x ∈ (R.site n).pool) (hy : y ∈ (R.site n).pool)
    (swap : R.H t = insert y ((R.H s).erase x)) :
    R.occupied t n = insert y ((R.occupied s n).erase x) ∧
      ∀ m, m ≠ n → R.occupied t m = R.occupied s m := by
  unfold occupied
  rw [swap, inter_insert_of_mem hy, inter_erase]
  refine ⟨rfl, ?_⟩
  intro m ne
  have sep := disjoint_left.mp (R.disjoint ne.symm)
  have h : x ∉ (R.site m).pool ∩ R.H s := fun he => sep hx (mem_inter.mp he).1
  rw [inter_insert_of_notMem (sep hy), inter_erase, erase_eq_of_notMem h]

theorem step_size {s t : S} (step : Swaps R.site R.H s t) (m : N) :
    (R.occupied t m).card = (R.occupied s m).card := by
  obtain ⟨n, x, y, hx, hy, swap⟩ := step
  obtain ⟨localSwap, rest⟩ := R.swap_sets (mem_inter.mp hx).1 (mem_sdiff.mp hy).1 swap
  by_cases h : m = n
  · subst m
    have fresh : y ∉ (R.occupied s n).erase x :=
      fun hm => (mem_sdiff.mp hy).2 (mem_inter.mp (mem_erase.mp hm).2).2
    rw [localSwap, card_insert_of_notMem fresh]
    exact card_erase_add_one hx
  rw [rest m h]

theorem invariant (s : S) (n : N) :
    (R.occupied s n).card = (R.occupied R.root n).card := by
  induction R.reached s with
  | refl => rfl
  | tail _ step ih => exact (R.step_size step n).trans ih

/-- The abstract exchange rule follows from substitution on the entire H side.
No information about which vertices stay high after a swap is required. -/
def family : Family S N V where
  pool n := (R.site n).pool
  occupancy n := (R.occupied R.root n).card
  occupied := R.occupied
  high s n x := R.moving s x ∧ x ∈ (R.site n).pool
  within _ _ := inter_subset_left
  size := R.invariant
  high_mem s _ x h := mem_inter.mpr ⟨h.2, R.high_mem s x h.1⟩
  exchange := by
    intro s n x y high hy free
    have off : y ∉ R.H s := fun h => free (mem_inter.mpr ⟨hy, h⟩)
    obtain ⟨t, swap⟩ := R.release s n x y high.1 high.2 hy off
    exact ⟨t, R.swap_sets high.2 hy swap⟩

theorem pool_sizes (n : N) :
    ((R.site n).seven = true ∧ (R.family.pool n).card = 4 ∧
      1 ≤ R.family.occupancy n ∧ R.family.occupancy n ≤ 3) ∨
    ((R.site n).seven = false ∧ (R.family.pool n).card ≤ 4 ∧
      ((R.family.occupancy n = 1 ∧ 2 ≤ (R.family.pool n).card) ∨
       (R.family.occupancy n = 2 ∧ 3 ≤ (R.family.pool n).card))) := by
  have h := (R.site n).sizes _ (R.activation n)
  have eq : ((R.site n).pool ∩ R.H (R.active n)).card = R.family.occupancy n :=
    R.invariant (R.active n) n
  rw [eq] at h
  exact h

end Restriction

end BK9.V3.Slots
