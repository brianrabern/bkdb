import HistoriesOrdinaryPlace
import InactivePlacement

/-! XIII §2. A legal reference-B choice, equal to the absent partner
whenever the partner is on B. This includes the complete-seven case. -/
namespace BK9.V3.Histories.Display
open Finset SimpleGraph Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel M.Adj]
  {A : MovingSystem G} {s t : A.State} {W U : Finset V} {l b u : V}
  {X Y : A.Node} (d : Display A t M W U l b X Y)
  (hu : u ∈ U) (hit : u ∈ movingCarrier G A.ref Y.val)
  (gain : cost G (A.H s) = cost G ((A.H s).erase u) + 5)
include d hu hit gain

theorem place :
    ∃ y ∈ A.ref.rows Y.val, y ∈ anchors G s.val.state.B u ∧
      ExtraPlace G A.p s.val.state u y ∧ (b ∉ A.H s → y = b) := by
  by_cases large : Large G u
  case neg => exact d.ordinary_place hu hit large gain
  have f := A.ref_four Y
  have full := (mem_movingCarrier.mp hit).1.resolve_left fun h =>
    disjoint_right.mp (A.joint.base.tied.stable A.min).primary.disj (d.old hu) (f.sub h)
  have big := large.five A.min (f.four.insert full) (mem_insert_self ..)
    (mem_insert_of_mem d.right)
  obtain ⟨c,seven⟩ := A.large_carrier (i := Y) ⟨b,d.right,big⟩
  have ok (y) : ExtraPlace G A.p s.val.state u y := .inl ⟨_,c,seven.card_eq,hit⟩
  have j := A.at_state s
  have key := gain_index A.min j f (mem_sdiff.mp (d.fixed hu s)).1 gain
    ((d.membership hu s Y).mp hit)
  by_cases out : b ∉ A.H s
  · have bs := j.stage.occupant A.min (A.four s Y) (actualRows_in j.back _ d.right)
      ((j.stage.tied.filled b).resolve_right out)
    exact ⟨b,d.right,key ▸ bs,ok _,fun _ => rfl⟩
  have sub : A.ref.rows Y.val ⊆ A.carrier Y :=
    fun _ h => mem_movingCarrier.mpr ⟨Or.inl h,A.joint.base.off_B A.min (f.sub h)⟩
  have le := card_le_card (union_subset sub (A.current_sub s Y))
  rw [seven.card_eq] at le
  have n := card_union_add_card_inter (A.ref.rows Y.val) (s.val.rows Y.val)
  rw [f.four.card_eq,(A.four s Y).four.card_eq] at n
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.ref.rows Y.val ∩ s.val.rows Y.val).card by omega)
  obtain ⟨row,mem⟩ := mem_inter.mp hy
  exact ⟨y,row,key ▸ mem,ok _,fun h => (out h).elim⟩

end BK9.V3.Histories.Display
