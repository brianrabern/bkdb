import InactivePlacement
import LaterComparisons

/-! # A353 v2 XV §§5–6. Contacts of fixed off-label rows
on the actual moving system at a later state -/

namespace BK9.V3.Partition.MovingSystem
open Finset Slots

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (A : MovingSystem G) {s : A.State}
  {i : A.Node} {u w b : V}

theorem later_member (wi : w ∈ A.pool i) (ui : u ∈ A.carrier i)
    (fixed : ∀ k, u ∉ A.pool k) : G.Adj u w :=
  A.carrier_clique i u ui w (A.pool_carrier i wi) (fun h => fixed i (h.symm ▸ wi))

theorem later_opposite (own : u ∈ A.H s) (off : Off s.val.state.right u)
    (gain : GainFive G (A.H s) u) (bi : b ∈ A.pool i)
    (out : b ∉ A.H s) (e : G.Adj u b) : u ∈ A.carrier i := by
  have hit : b ∈ s.val.rows i.val := by
    rw [← A.carrier_four]
    exact mem_sdiff.mpr ⟨A.pool_carrier i bi,out⟩
  have h := ((A.at_state s).stage.tied.stable A.min).primary.flip
  have f := A.four s i
  have eq := h.opp_coincide A.min.degree_le own gain f.sub f.four hit e
  refine (A.carrier_iff own).mpr ⟨?_,off⟩
  rw [eq]
  exact fun _ hz => (mem_anchors.mp hz).2

end BK9.V3.Partition.MovingSystem
