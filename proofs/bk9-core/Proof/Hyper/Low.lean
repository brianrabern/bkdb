import Hyper.Mark

/-!
# Low holes (v3 note A-019 §1)

`Ctx E` collects the hypotheses of the four-colour lemma.  A vertex is *low* if it is removable
of degree four.  At an optimal split whose hole is low, both sides are tight, every edge at the
hole is ordinary and lies in one of the two sides, and each side carries a mark.

* `LowSplit.tight`, `LowSplit.edge`, `LowSplit.edge_card`, `LowSplit.nbr`.
* `OptSplit.move_smark`, `rem_of_mem_smark`: vertices of a mark can become the hole and are
  removable in `E`.
* `exists_low_edge`: every mark has two adjacent low vertices.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- The hypotheses of the four-colour lemma (A-019 §1). -/
structure Ctx (E : Finset (Finset V)) : Prop where
  wf : WF E
  ncol : ¬ HCol E 4
  deg5 : ∀ v, Rem E 4 v → hdeg E v ≤ 5
  ind : ∀ u v, Rem E 4 u → Rem E 4 v → hdeg E u = 5 → hdeg E v = 5 → ¬ OAdj E u v

/-- Removable of degree four. -/
def Low (E : Finset (Finset V)) (v : V) : Prop := Rem E 4 v ∧ hdeg E v = 4

/-- An optimal split whose hole is low. -/
def LowSplit (E : Finset (Finset V)) (x : V) (A B : Finset V) : Prop :=
  OptSplit E x A B ∧ hdeg E x = 4

/-- The mark on the side `A` of a split with hole `x`. -/
noncomputable def smark (E : Finset (Finset V)) (x : V) (A : Finset V) : Finset V :=
  markOf (inside E (insert x A))

variable {E : Finset (Finset V)} {x : V} {A B : Finset V}


section Tight

variable (hC : Ctx E) (ho : OptSplit E x A B) (hT : hdeg (inside E (insert x A)) x = 2)


end Tight

section LowSplit

variable (hC : Ctx E) (hl : LowSplit E x A B)


end LowSplit


end BK9.Hyper
