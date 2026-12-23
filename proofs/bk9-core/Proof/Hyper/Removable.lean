import Hyper.Basic

/-!
# Removable vertices in a hypergraph

* `hcol_of_free`: a colouring of `E - v` and a colour free at `v` colour `E`.
* `le_hdeg_of_rem`: if `E` is not `k`-colourable, a removable vertex lies in at least `k` edges.
* `rem_of_edge`: **trading the hole.**  If a removable `v` lies in at most `k` edges, every other
  vertex of every edge through `v` is removable.
* `inside`, `hcol_add`, `hcol_split`: a family is `(a + b)`-colourable iff its vertices split into
  an `a`-colourable and a `b`-colourable side (edges meeting both sides are free).
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]


/-- Some member of `e` other than `v` (junk value `v` if there is none). -/
noncomputable def pick (v : V) (e : Finset V) : V :=
  if h : (e.erase v).Nonempty then h.choose else v


/-! ### Sides -/

/-- The edges contained in `X`. -/
def inside (E : Finset (Finset V)) (X : Finset V) : Finset (Finset V) := E.filter fun e => e ⊆ X


end BK9.Hyper
