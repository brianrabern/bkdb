import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Option

/-!
# Disjoint colour requests (A350 §§1 and 5)

Each incidence label in `E` belongs to one request and names one position.
Distinct labels may have the same owner and position. Only the final selection
must be injective on positions, both inside each request and across requests.
-/

namespace BK9.V3.Requests

open Finset

variable {R P I : Type*}

/-- One separate slot for each of the copies of each request. -/
abbrev Slot (d : R → ℕ) := Σ r, Fin (d r)

/-- A globally injective assignment with an offering incidence for each slot. -/
def Selection (E : Finset I) (owner : I → R) (pos : I → P) (d : R → ℕ) : Prop :=
  ∃ pick : Slot d → P, Function.Injective pick ∧
    ∀ s, ∃ i ∈ E, owner i = s.1 ∧ pos i = pick s

/-- Recover the requested number of distinct positions as a finset per request. -/
theorem Selection.disjoint_sets {E : Finset I} {owner : I → R} {pos : I → P} {d : R → ℕ}
    (h : Selection E owner pos d) :
    ∃ A : R → Finset P, (∀ r, (A r).card = d r ∧
      ∀ p ∈ A r, ∃ i ∈ E, owner i = r ∧ pos i = p) ∧
      Pairwise (fun r r' => Disjoint (A r) (A r')) := by
  classical
  obtain ⟨pick, inj, hit⟩ := h
  let A (r : R) := univ.image (fun j : Fin (d r) => pick ⟨r, j⟩)
  refine ⟨A, fun r => ⟨?_, ?_⟩, ?_⟩
  · have distinct : Function.Injective (fun j : Fin (d r) => pick ⟨r, j⟩) := by
      intro j k eq
      exact eq_of_heq (Sigma.mk.inj (inj eq)).2
    unfold A
    rw [card_image_of_injective _ distinct, card_univ, Fintype.card_fin]
  · intro p hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    exact hit ⟨r, j⟩
  · intro r r' ne
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨j, _, eq⟩ := mem_image.mp hp
    obtain ⟨k, _, eq'⟩ := mem_image.mp hp'
    exact ne (congrArg Sigma.fst (inj (eq.trans eq'.symm)))

variable [Finite R] [DecidableEq R] [DecidableEq P]

/-- Project an arbitrary set of slots to its whole requests. Completing those
requests increases the number of slots without changing the offered positions. -/
theorem duplicate (d : R → ℕ) (offer : R → Finset P)
    (whole : ∀ S : Finset R, ∑ r ∈ S, d r ≤ (S.biUnion offer).card) :
    ∃ pick : Slot d → P, Function.Injective pick ∧ ∀ s, pick s ∈ offer s.1 := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun s : Slot d => offer s.1)).mp
  intro T
  have sub : T ⊆ (T.image Sigma.fst).sigma (fun r => (univ : Finset (Fin (d r)))) :=
    fun s hs => mem_sigma.mpr ⟨mem_image_of_mem _ hs, mem_univ _⟩
  have size := card_le_card sub
  simp only [card_sigma, card_univ, Fintype.card_fin] at size
  have h := whole (T.image Sigma.fst)
  rw [image_biUnion] at h
  exact size.trans h

variable (E : Finset I) (owner : I → R) (pos : I → P) (d : R → ℕ)

/-- If an allowed extra occurrence costs `b` units of slack, count each set
of incidences by its position fibres and then apply Hall to the slots. -/
private theorem select_of_counts (cap : P → ℕ) (b : ℕ)
    (capacity : ∀ p, (E.filter fun i => pos i = p).card ≤ cap p)
    (budget : ∀ N : Finset P, ∑ p ∈ N, cap p ≤ 2 * N.card + b)
    (supply : ∀ S : Finset R, 2 * (∑ r ∈ S, d r) + b ≤
      (E.filter fun i => owner i ∈ S).card + 1) :
    Selection E owner pos d := by
  let offer (r : R) := (E.filter fun i => owner i = r).image pos
  have whole (S : Finset R) : ∑ r ∈ S, d r ≤ (S.biUnion offer).card := by
    let F := E.filter fun i => owner i ∈ S
    have sub : F.image pos ⊆ S.biUnion offer := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      obtain ⟨hiE, hiS⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr ⟨owner i, hiS, mem_image_of_mem _ (mem_filter.mpr ⟨hiE, rfl⟩)⟩
    have upper : F.card ≤ 2 * (F.image pos).card + b := by
      have maps : Set.MapsTo pos (↑F) (↑(F.image pos)) := fun _ h => mem_image_of_mem _ h
      rw [card_eq_sum_card_fiberwise maps]
      refine le_trans (sum_le_sum ?_) (budget _)
      intro p _
      exact (card_le_card (filter_subset_filter _ (show F ⊆ E from filter_subset ..))).trans
        (capacity p)
    have lower : 2 * (∑ r ∈ S, d r) + b ≤ F.card + 1 := supply S
    have := card_le_card sub
    omega
  obtain ⟨pick, hinj, hit⟩ := duplicate d offer whole
  refine ⟨pick, hinj, fun s => ?_⟩
  obtain ⟨i, hi, eq⟩ := mem_image.mp (hit s)
  exact ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2, eq⟩

/-- A350 §1. Every collection of whole requests may be short by one incidence
in total. An individual position may occur twice even within one request. -/
theorem select
    (twice : ∀ p, (E.filter fun i => pos i = p).card ≤ 2)
    (supply : ∀ S : Finset R, 2 * (∑ r ∈ S, d r) - 1 ≤
      (E.filter fun i => owner i ∈ S).card) :
    Selection E owner pos d := by
  apply select_of_counts E owner pos d (fun _ => 2) 0 twice
  · intro N
    rw [sum_const_nat (fun _ _ => rfl)]
    omega
  · intro S
    have := supply S
    omega

/-- An individual lower bound sufficient for §1. One designated request may
offer one incidence less than twice its demand. Every other request is full. -/
theorem select_of_one_short (q : R)
    (twice : ∀ p, (E.filter fun i => pos i = p).card ≤ 2)
    (each : ∀ r, 2 * d r ≤ (E.filter fun i => owner i = r).card +
      if r = q then 1 else 0) :
    Selection E owner pos d := by
  apply select E owner pos d twice
  intro S
  have h := sum_le_sum (s := S) (fun r _ => each r)
  rw [← mul_sum, sum_add_distrib, sum_card_fiberwise_eq_card_filter, sum_ite_eq'] at h
  split at h <;> omega

/-- A350 §5. One exceptional position may occur three times. A full two
incidences per slot over each collection now suffice, with no unit subtracted. -/
theorem select_one_extra (x : P)
    (three : (E.filter fun i => pos i = x).card ≤ 3)
    (twice : ∀ p, p ≠ x → (E.filter fun i => pos i = p).card ≤ 2)
    (supply : ∀ S : Finset R, 2 * (∑ r ∈ S, d r) ≤
      (E.filter fun i => owner i ∈ S).card) :
    Selection E owner pos d := by
  apply select_of_counts E owner pos d (fun p => 2 + if p = x then 1 else 0) 1
  · intro p
    split
    · subst p
      exact three
    · exact twice p ‹p ≠ x›
  · intro N
    rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), sum_ite_eq']
    split <;> omega
  · exact fun S => Nat.add_le_add_right (supply S) 1

/-- In §5 each request individually offers at least twice its demand. -/
theorem select_one_extra_of_individual (x : P)
    (three : (E.filter fun i => pos i = x).card ≤ 3)
    (twice : ∀ p, p ≠ x → (E.filter fun i => pos i = p).card ≤ 2)
    (each : ∀ r, 2 * d r ≤ (E.filter fun i => owner i = r).card) :
    Selection E owner pos d := by
  apply select_one_extra E owner pos d x three twice
  intro S
  have h := sum_le_sum (s := S) (fun r _ => each r)
  rwa [← mul_sum, sum_card_fiberwise_eq_card_filter] at h

/-- The §5 request family. `none` is the input to the seven, `some c` a cycle. -/
def oneAndTriples {C : Type*} : Option C → ℕ
  | none => 1
  | some _ => 3

/-- The second input of §5 supplies four incidences for one input slot and at
least six for each cycle triple. The condition on x is across *all* requests. -/
theorem select_one_and_triples {C : Type*} [Finite C] [DecidableEq C]
    (request : I → Option C) (x : P)
    (three : (E.filter fun i => pos i = x).card ≤ 3)
    (twice : ∀ p, p ≠ x → (E.filter fun i => pos i = p).card ≤ 2)
    (input : 4 ≤ (E.filter fun i => request i = none).card)
    (cycles : ∀ c, 6 ≤ (E.filter fun i => request i = some c).card) :
    Selection E request pos oneAndTriples := by
  apply select_one_extra_of_individual E request pos oneAndTriples x three twice
  rintro (_ | c)
  · exact le_trans (by decide : 2 * 1 ≤ 4) input
  · exact cycles c

end BK9.V3.Requests
