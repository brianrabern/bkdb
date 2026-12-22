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

/-- An ordinary clique: any two members are joined by an edge of size two. -/
def OClique (E : Finset (Finset V)) (Q : Finset V) : Prop :=
  ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Finset V) ∈ E

/-- The vertices of `E`. -/
def verts (E : Finset (Finset V)) : Finset V := E.biUnion id

theorem mem_verts {E : Finset (Finset V)} {v : V} : v ∈ verts E ↔ ∃ e ∈ E, v ∈ e := by
  simp [verts]

theorem mem_del {E : Finset (Finset V)} {v : V} {e : Finset V} :
    e ∈ del E v ↔ e ∈ E ∧ v ∉ e := by
  simp [del]

omit [DecidableEq V] in
theorem HCol.mono {E F : Finset (Finset V)} {k : ℕ} (h : HCol E k) (hF : F ⊆ E) : HCol F k := by
  obtain ⟨c, hc1, hc2⟩ := h
  exact ⟨c, hc1, fun e he => hc2 e (hF he)⟩

theorem OAdj.symm {E : Finset (Finset V)} {u v : V} (h : OAdj E u v) : OAdj E v u :=
  ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩

/-- **Note A-020 in hypergraph form.**  If `E` is not 5-colourable, some vertex is removable,
every removable vertex has degree at most six, and each removable vertex of degree six has at most
one neighbour (by an edge of size two) among the removable vertices of degree six, then `E`
contains an ordinary six-clique. -/
def HyperMatching (V : Type*) [DecidableEq V] : Prop :=
  ∀ E : Finset (Finset V), WF E → ¬ HCol E 5 → (∃ v, Rem E 5 v) →
    (∀ v, Rem E 5 v → hdeg E v ≤ 6) →
    (∀ v a b, Rem E 5 v → hdeg E v = 6 → Rem E 5 a → hdeg E a = 6 → Rem E 5 b → hdeg E b = 6 →
      OAdj E v a → OAdj E v b → a = b) →
    ∃ Q : Finset V, Q.card = 6 ∧ OClique E Q

end BK9.Hyper
