import InactivePools
import Slots.Pools

/-! A walk in the restricted lift projects to swaps of the actual pools,
with every intermediate lift retained as a state. -/
namespace BK9.V3.Partition
open Finset Static HighLabels Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D I Q : Finset V}
  {P : Finset (Finset V)} {x y u v a b c : V}

namespace MovingSystem
variable (A : MovingSystem G) {s t : A.State} {i h : A.Node}


theorem entrant (w : Witness G (A.H s \ A.D) J W)
    (hx : x ∈ movingHighs s.val.state J W)
    (eq : s.val.rows i.val = anchors G s.val.state.B x)
    (old : y ∈ A.ref.state.B) (hit : y ∈ anchors G s.val.state.B x)
    (ok : Large G x ∨ OptionAt G A.p s.val.state y) : y ∈ A.pool i := by
  have j := A.at_state s
  have mem := A.joint.base.occupant A.min (A.ref_four i)
    (actualRows_in j.path i.val (eq.symm ▸ hit : y ∈ s.val.rows i.val)) old
  unfold pool
  by_cases big : Large G x
  · rwa [(j.pool_at A.min w hx eq).1 big]
  rw [(j.pool_at A.min w hx eq).2 big]
  exact mem_inter.mpr ⟨mem,mem_options.mpr (ok.resolve_left big)⟩

variable {site : A.Node → Slots.Site V} (pools : ∀ i, (site i).pool = A.pool i)
include pools

theorem projects {n : Lift V} (step : MovingTurn G A.p A.D A.ref s.val n) :
    Slots.Swaps site A.H s ⟨n,s.property.tail step⟩ := by
  cases step with
  | @move J d W x y w hx old hit ok =>
    have mv : A.moving s x := ⟨J,d,W,w,hx⟩
    obtain ⟨i,xi⟩ := A.member mv
    have yi := A.entrant w hx (A.candidate_row mv xi) old hit ok
    have out := disjoint_left.mp ((A.at_state s).stage.tied.stable A.min).primary.disj
      (mem_anchors.mp hit).1
    refine ⟨i,x,y,?_,?_,rfl⟩
    · rw [pools]
      exact mem_inter.mpr ⟨xi,(mem_sdiff.mp (A.moving_mem mv)).1⟩
    rw [pools]
    exact mem_sdiff.mpr ⟨yi,out⟩

theorem reached (s : A.State) : ReflTransGen (Slots.Swaps site A.H) A.start s := by
  obtain ⟨n,path⟩ := s
  induction path with
  | refl => exact .refl
  | @tail k n walk step ih =>
    exact ih.tail (A.projects (s := ⟨k,walk⟩) pools step)

end MovingSystem
end BK9.V3.Partition
