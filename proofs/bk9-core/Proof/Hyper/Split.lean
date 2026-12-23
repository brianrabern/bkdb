import Hyper.Removable
import Hyper.Basic

/-!
# Splits into two 2-colourable sides (v3 note A-019 §1, first half)

A *split* of `E` is a hole `h` and a partition of the other vertices into two sides `A`, `B` whose
inside edges are 2-colourable.  Its cost is the number of edges inside the sides.  An optimal split
minimises the cost over all holes.

For an optimal split of a family that is not 4-colourable, with `F = inside E (A + h)`:

* `OptSplit.not_hcol_side`: `F` is not 2-colourable;
* `OptSplit.two_le_side`: the hole lies in at least two edges of `F`;
* `OptSplit.side_le`: a vertex removable in `F` lies in no more edges of `F` than the hole;
* `OptSplit.move`: such a vertex with equally many edges is the hole of another optimal split;
* `OptSplit.side_add_le`: the two sides use disjoint sets of edges at the hole.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- A hole and two 2-colourable sides. -/
def Split (E : Finset (Finset V)) (h : V) (A B : Finset V) : Prop :=
  h ∈ verts E ∧ A ∪ B = (verts E).erase h ∧ Disjoint A B ∧
    HCol (inside E A) 2 ∧ HCol (inside E B) 2

/-- The number of edges inside the two sides. -/
def scost (E : Finset (Finset V)) (A B : Finset V) : ℕ := (inside E A).card + (inside E B).card

/-- A split of minimum cost over all holes. -/
def OptSplit (E : Finset (Finset V)) (h : V) (A B : Finset V) : Prop :=
  Split E h A B ∧ ∀ h' A' B', Split E h' A' B' → scost E A B ≤ scost E A' B'


section Split

variable {E : Finset (Finset V)} {h : V} {A B : Finset V}


end Split

section OptSplit

variable {E : Finset (Finset V)} {h : V} {A B : Finset V}


end OptSplit

end BK9.Hyper
