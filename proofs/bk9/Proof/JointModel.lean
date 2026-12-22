import JointTerminal
import AbsentContact
import InactiveMovingFamily

/-! # XIII. Recover all joint hypotheses from the actual restricted family -/
namespace BK9.V3.Partition.MovingSystem
open Finset SimpleGraph Slots
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    (A : MovingSystem G) {s t : A.State} {i h : A.Node}
    {S T : Finset V} {P : Finset (Finset V)} {x y u : V}

noncomputable def model : JointFamily A.family where
  p := A.p
  D := A.D
  reference := A.ref
  state s := s.val
  joint := A.at_state
  side _ := rfl
  old i := by
    rw [A.family_pool]
    exact (A.pool_sub i).trans (A.ref_four i).sub
  clean := by
    intro s J W P o
    exact disjoint_left.mpr fun _ h => (mem_sdiff.mp ((A.witness o).sub h)).2
  frozen s t := (A.right s).trans (A.right t).symm
  books := by
    intro s J W P o R h
    classical
    rw [(A.occurs_iff.mp o).2] at h
    exact (mem_protectedFours.mp h).1
  candidate_off := by
    intro i s x hx
    rw [A.family_pool] at hx
    exact A.carrier_off s (A.pool_carrier i hx)

theorem row_off (d : MovingTerminal A.family s J S P T x y i h)
    (ut : u ∈ T) (t : A.State) : Off t.val.state.right u :=
  d.off A.model A.min ut t

theorem row_external (d : MovingTerminal A.family s J S P T x y i h)
    (ut : u ∈ T) (outside : u ∉ A.carrier i) :
    Histories.External G A.p A.D A.ref s.val u x :=
  A.candidate_external (d.fixed ut s) (A.row_off d ut s) (A.high_iff.mp d.high).2
    (mem_inter.mp d.occupied).2 (d.adjacent ut) outside

end BK9.V3.Partition.MovingSystem
