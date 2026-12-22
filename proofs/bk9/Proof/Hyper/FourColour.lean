import Hyper.Walk
import Hyper.Returning
import Hyper.FourColourStep

/-!
# The four-colour lemma (v3 note A-019, §1)

`four_colour`: a well-formed hypergraph that is not 4-colourable, has a removable vertex, has all
removable vertices of degree at most five and no two adjacent removable vertices of degree five,
contains an ordinary five-clique or has an `O₅` component.

The proof is by induction on the number of vertices: the returning argument (`exists_retInput`,
`k5minus_of_retInput`) gives a five-clique or a five-clique minus an edge, and
`four_colour_step` identifies the two ends of the missing edge.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

theorem four_colour_aux : ∀ (n : ℕ) (E : Finset (Finset V)), (verts E).card = n → Ctx E →
    (∃ v, Rem E 4 v) → HasK5 E ∨ HasO5 E := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hn hC hrem
    rcases k5minus_of_retInput hC (exists_retInput hC hrem) with hK | ⟨l₁, l₂, l₃, p, q, hK⟩
    · exact Or.inl hK
    · exact four_colour_step hC hK fun E' hlt hC' hrem' =>
        ih (verts E').card (hn ▸ hlt) E' rfl hC' hrem'

/-- **The four-colour lemma** (A-019, §1). -/
theorem four_colour {E : Finset (Finset V)} (hC : Ctx E) (hrem : ∃ v, Rem E 4 v) :
    HasK5 E ∨ HasO5 E :=
  four_colour_aux _ E rfl hC hrem

end BK9.Hyper
