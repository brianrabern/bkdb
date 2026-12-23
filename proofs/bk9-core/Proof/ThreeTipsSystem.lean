import ThreeTipsMoving
import ThreeTipsCandidate
import InactivePools

/-! A353 v2 XV §1. Use the actual carriers and the actual reference
pools of the moving system. A carrier member is automatically off every
H label, so the no-four argument only handles exterior contacts. -/

namespace BK9.V3.Partition.MovingSystem
open Finset HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W : Finset V} {P : Finset (Finset V)}
  {x a b c u : V} (A : MovingSystem G) {s : A.State} (o : A.occurs s J W P)
include o

theorem lone_at : LoneHighContact J W P := by
  rw [(A.occurs_iff.mp o).2]
  exact (A.at_state s).lone_high_contact A.min o.1


theorem low_outside_pool (hx : x ∈ protectedSet J W P) (ha : OffHigh J W P a)
    (xa : J.Adj x a) (hu : u ∈ lowPart J 4 W) (xu : J.Adj x u)
    (i : A.Node) : u ∉ A.pool i := by
  rw [(A.occurs_iff.mp o).2] at hx ha
  intro mem
  have old := (A.ref_four i).sub (A.pool_sub i mem)
  apply disjoint_left.mp (A.joint.base.tied.stable A.min).primary.disj old
  apply (A.at_state s).protected_low_origin A.min o.1 hx ha xa hu xu
  intro Q h _ uq
  rw [← (A.occurs_iff.mp o).2] at h
  exact A.fixed_label o h uq i mem


end BK9.V3.Partition.MovingSystem
