import ThreeTipsFailure
import Partition.ThreeExternal

/-! A353 v2 VIII §4. The actual receipt cap for every witness at a
joint maximum, with the true twins included. -/

namespace BK9.V3.Partition
open Finset Static Inactive Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R X : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}
  {l k : Lift V}

theorem Witness.low_receipts (w : Witness G (k.state.H \ D) J W)
    (m : Reverse.Minimum G) (j : Joint G p D l k) : LowReceipts G J k.state W := by
  by_contra fail
  obtain ⟨v,low,X,three,ext,limit⟩ := w.failed_receipts m j fail
  exact j.three_external m w (mem_filter.mp low).1 three ext limit

theorem Joint.inactive_inputs (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) :
    let U := typeURows G J k.state W
    let P := activeGroups G J k.state.B W U
    ∃ T, Data J W P U T ∧ Threes J W P U T (oppositeNode G J k.state.B W U)
      (countedContacts G k.state.B) :=
  w.inactive_inputs m j.stage.tied j.stage.declared (j.start_separation m) (w.low_receipts m j)

end BK9.V3.Partition
