import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Hypergraphs for the matching theorem (v3 notes A-019, A-020)

A hypergraph is a finite family `E : Finset (Finset V)` of edges, each of size at least two
(`WF`).  Vertices are the members of edges.  Following the notes:

* a colouring (`HCol`) makes every edge non-monochromatic;
* deleting a vertex deletes every edge through it (`del`);
* the degree (`hdeg`) counts the edges through a vertex;
* a vertex is removable for `k` colours (`Rem`) if deleting it leaves a `k`-colourable family;
* adjacency and cliques (`OAdj`, `OClique`) refer to edges of size two only.

Edges form a set, not a multiset: parallel edges produced by a reduction merge.  That can only
lower degrees, which is the direction every hypothesis of the notes tolerates.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- Every edge has at least two vertices. -/
def WF (E : Finset (Finset V)) : Prop := ∀ e ∈ E, 2 ≤ e.card

/-- `E` has a colouring with `k` colours in which no edge is monochromatic. -/
def HCol (E : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v, c v < k) ∧ ∀ e ∈ E, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b

/-- Delete the vertex `v` together with every edge through it. -/
def del (E : Finset (Finset V)) (v : V) : Finset (Finset V) := E.filter fun e => v ∉ e

/-- The number of edges through `v`. -/
def hdeg (E : Finset (Finset V)) (v : V) : ℕ := (E.filter fun e => v ∈ e).card

/-- `v` is removable for `k` colours. -/
def Rem (E : Finset (Finset V)) (k : ℕ) (v : V) : Prop := HCol (del E v) k

/-- Ordinary adjacency: an edge of size two. -/
def OAdj (E : Finset (Finset V)) (u v : V) : Prop := u ≠ v ∧ ({u, v} : Finset V) ∈ E


/-- The vertices of `E`. -/
def verts (E : Finset (Finset V)) : Finset V := E.biUnion id


end BK9.Hyper
