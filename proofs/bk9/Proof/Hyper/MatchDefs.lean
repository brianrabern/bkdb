import Hyper.O5
import Hyper.Hall

/-!
# Interface for the matching theorem (v3 note A-020)

* `MHyp E`: the hypotheses of the theorem for the hypergraph `E`.
* `HasK6 E`: an ordinary six-clique.
* `IHyp E`: the induction hypothesis, i.e. the theorem for all hypergraphs with fewer vertices.
* `XSel E X`: the outcome of A-020 §1, the choice of the independent set `X`.  Writing
  `V = verts E \ X` and `EV = inside E V`: `EV` satisfies the hypotheses `Ctx` of the four-colour
  lemma and has a removable vertex; a vertex removable in `EV` is removable in `E` and has an edge
  whose other members all lie in `X`; if moreover it has degree five in `EV`, it has degree six in
  `E` and those other members are all removable of degree six.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- The hypotheses of the matching theorem. -/
structure MHyp (E : Finset (Finset V)) : Prop where
  wf : WF E
  ncol : ¬ HCol E 5
  exR : ∃ v, Rem E 5 v
  deg6 : ∀ v, Rem E 5 v → hdeg E v ≤ 6
  mat : ∀ v a b, Rem E 5 v → hdeg E v = 6 → Rem E 5 a → hdeg E a = 6 → Rem E 5 b →
    hdeg E b = 6 → OAdj E v a → OAdj E v b → a = b

/-- `E` has an ordinary six-clique. -/
def HasK6 (E : Finset (Finset V)) : Prop := ∃ Q : Finset V, Q.card = 6 ∧ OClique E Q

/-- The matching theorem holds for every hypergraph with fewer vertices than `E`. -/
def IHyp (E : Finset (Finset V)) : Prop :=
  ∀ E' : Finset (Finset V), (verts E').card < (verts E).card → MHyp E' → HasK6 E'

/-- The choice of `X` in A-020 §1. -/
structure XSel (E : Finset (Finset V)) (X : Finset V) : Prop where
  sub : X ⊆ verts E
  indep : ∀ e ∈ E, ¬ e ⊆ X
  ctx : Ctx (inside E (verts E \ X))
  exR : ∃ d, Rem (inside E (verts E \ X)) 4 d
  remJ : ∀ v, Rem (inside E (verts E \ X)) 4 v → Rem E 5 v
  edgeX : ∀ v, Rem (inside E (verts E \ X)) 4 v → ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X
  contact : ∀ v, Rem (inside E (verts E \ X)) 4 v → hdeg (inside E (verts E \ X)) v = 5 →
    hdeg E v = 6 ∧ ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X ∧
      ∀ w ∈ e, w ≠ v → (Rem E 5 w ∧ hdeg E w = 6)

end BK9.Hyper
