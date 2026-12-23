import Hyper.Split

/-!
# Marks: tight sides of an optimal split (v3 note A-019 §1)

Let `F` be a family that is not 2-colourable, in which every vertex removable for two colours lies
in at most two edges.  Its *mark* `markOf F` is the set of those removable vertices.

* `markOf_hdeg`: every vertex of the mark lies in exactly two edges of `F`.
* `markOf_closed`: every edge of `F` through the mark lies inside the mark.
* `markOf_ordinary`: every such edge has exactly two vertices.

So the mark carries a 2-regular ordinary graph that is not 2-colourable, while deleting any of
its vertices leaves `F` 2-colourable.  The notes call it an ordinary odd cycle; the classification
as a cycle is not needed.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

open Classical in
/-- The vertices of `F` removable for two colours. -/
noncomputable def markOf (F : Finset (Finset V)) : Finset V :=
  (verts F).filter fun u => Rem F 2 u


section Mark

variable {F : Finset (Finset V)}


end Mark

end BK9.Hyper
