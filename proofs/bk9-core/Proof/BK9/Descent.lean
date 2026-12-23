import BK9.Critical

/-!
# The descent and one exchange

`I` is a maximum independent set of a graph `G` with `Δ ≤ 9` that is not 8-colourable.  A
*descendant* is a set `H` disjoint from `I` with `Crit G 7 H`.

Sources: the main reduction in `findings/01-where-it-stands.md` (steps 1 and 3), and
`findings/10-descendant-exchange.md`, §§1 and 3.

Hitting every `K₈` with `I` is only needed to make `H` free of `K₈`; that clause is `Crit`-free
and is recorded separately as `cliqueFree_of_hits`.
-/

open Finset

namespace BK9

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `J` is an independent set. -/
def Indep (G : SimpleGraph V) (J : Finset V) : Prop := ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b

/-- `J` is an independent set of maximum size. -/
structure MaxIndep (G : SimpleGraph V) (J : Finset V) : Prop where
  indep : Indep G J
  maximum : ∀ K, Indep G K → K.card ≤ J.card


omit [DecidableRel G.Adj] in
theorem Indep.insert_of {J : Finset V} (hJ : Indep G J) {v : V} (hv : ∀ u ∈ J, ¬ G.Adj v u) :
    Indep G (insert v J) := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with h1 | h1 <;> rcases mem_insert.mp hb with h2 | h2
  · exact hab.ne (h1.trans h2.symm)
  · exact hv b h2 (h1 ▸ hab)
  · exact hv a h1 (h2 ▸ hab.symm)
  · exact hJ a h1 b h2 hab


/-! ### Degrees in a descendant -/

section Degrees

variable [Fintype V] {I W : Finset V}

/-- The descendant left when `I` is selected and `W` is the remainder. -/
def rest (I W : Finset V) : Finset V := univ \ (I ∪ W)

@[simp] theorem mem_rest {v : V} : v ∈ rest I W ↔ v ∉ I ∧ v ∉ W := by
  simp [rest]


end Degrees

/-! ### One exchange -/


end BK9
