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


end BK9.V3.Requests
