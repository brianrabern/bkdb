import ThreeTipsCap
import InactiveJoint

/-! VIII §§4–5. Alternative forms of the receipt bound for the original
witness and the simultaneous reductions at a joint maximum. -/

namespace BK9.V3.Partition
open Finset Static Inactive Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R X : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}
  {l k : Lift V}

theorem Joint.no_external_triple (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) : NoExternalTriple G J k.state W :=
  (j.receipts_iff m w).mp (w.low_receipts m j)

theorem WitnessGroups.joint_bounds
    (s : WitnessGroups G J p k.state D W (typeURows G J k.state W) T)
    (j : Joint G p D l k) : GroupBounds G J p k.state D W (typeURows G J k.state W) :=
  s.bounds (j.start_separation s.min) (s.witness.low_receipts s.min j)

end BK9.V3.Partition
