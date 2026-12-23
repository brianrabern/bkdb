import Hyper.Low

/-!
# The walk (v3 note A-019 §1, via A-014 §4)

Starting from a low split, repeatedly move the hole to a low vertex of the mark on the other side.
The walk records the splits it has left (`WRec`) and the vertices of the marks it has seen
(`Tch`, "touched").  Each step either reaches a mark all of whose non-hole vertices are new
(`fresh_step`: the number of untouched vertices drops) or returns to a mark already left
(`hit_case`: this produces `RetInput E`).

* `Inv`: the invariant of the walk.
* `hit_case`: a returning step gives `RetInput E`.
* `fresh_step`: a non-returning step preserves `Inv` and touches a new vertex.
* `retInput_of_inv`: the invariant gives `RetInput E`.
* `exists_retInput`: `RetInput E` holds as soon as some vertex is removable.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}


/-- A pair inside a set. -/
theorem pair_subset_of_mem {X : Finset V} {a b : V} (ha : a ∈ X) (hb : b ∈ X) :
    ({a, b} : Finset V) ⊆ X := by
  intro y hy
  rcases mem_insert.mp hy with h | h
  · exact h ▸ ha
  · exact mem_singleton.mp h ▸ hb

/-- A split the walk has left: hole, sides, and the low neighbour of the hole on the mark of `A`. -/
structure WRec (V : Type*) where
  x : V
  A : Finset V
  B : Finset V
  z : V

/-- The mark of a record without its hole. -/
noncomputable def kset (E : Finset (Finset V)) (r : WRec V) : Finset V :=
  (smark E r.x r.A).erase r.x


/-- A low split together with a low neighbour `z` of its hole on the mark of the side `A`. -/
structure Cur (E : Finset (Finset V)) (x : V) (A B : Finset V) (z : V) : Prop where
  hl : LowSplit E x A B
  zS : z ∈ smark E x A
  zlow : Low E z
  zx : z ≠ x
  edge : ({x, z} : Finset V) ∈ E

/-- What the walk knows about a record `r`, relative to the current split `(x, A, B)`. -/
structure RInv (E : Finset (Finset V)) (x : V) (A B Tch : Finset V) (r : WRec V) : Prop where
  ok : Cur E r.x r.A r.B r.z
  i1 : kset E r ⊆ Tch
  i2 : (kset E r ⊆ A ∧ ∀ e ∈ E, e ⊆ A → (∃ u ∈ e, u ∈ kset E r) → e ⊆ kset E r) ∨
    (kset E r ⊆ B ∧ ∀ e ∈ E, e ⊆ B → (∃ u ∈ e, u ∈ kset E r) → e ⊆ kset E r)
  i3 : ∀ u, u ∉ Tch → ((kset E r ⊆ A ∧ u ∈ B) ∨ (kset E r ⊆ B ∧ u ∈ A)) → u ∈ r.B
  i4 : kset E r ⊆ B → x ∈ r.B
  i5 : Disjoint (kset E r) (smark E x A)

/-- The invariant of the walk. -/
structure Inv (E : Finset (Finset V)) (x : V) (A B : Finset V) (z : V) (Tch : Finset V)
    (hist : List (WRec V)) : Prop where
  cur : Cur E x A B z
  sub : smark E x A ⊆ Tch
  i0 : ∀ w ∈ Tch, w ∈ smark E x A ∨ ∃ r ∈ hist, w ∈ kset E r
  recs : ∀ r ∈ hist, RInv E x A B Tch r


end BK9.Hyper
