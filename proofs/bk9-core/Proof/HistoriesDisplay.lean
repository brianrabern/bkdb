import HistoriesGain
import InactiveNodes
import Partition.MovingCarrier
import RecordGain

/-! XIII §1. A low triangle with two moving tips consists of original H
vertices. The ambient H labels cannot contain any of them. -/
namespace BK9.V3.Histories
open Finset SimpleGraph Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel M.Adj]

structure Display (A : MovingSystem G) (t : A.State)
    (M : SimpleGraph V) [DecidableRel M.Adj] (W U : Finset V)
    (l b : V) (X Y : A.Node) : Prop where
  witness : Witness G (A.H t \ A.D) M W
  triangle : LowTriangle M W U l b
  left : l ∈ A.ref.rows X.val
  right : b ∈ A.ref.rows Y.val

namespace Display
variable {A : MovingSystem G} {s t : A.State} {W U : Finset V} {l b u : V}
  {X Y : A.Node} (d : Display A t M W U l b X Y)
include d

theorem swap : Display A t M W U b l Y X := ⟨d.witness,d.triangle.swap,d.right,d.left⟩

theorem tip : HighAt M W l := by
  classical
  have w := d.witness.enlarge (show A.H t \ A.D ⊆ A.H t from sdiff_subset)
  exact (d.triangle.tip_high w.critical
    (w.critical_cap ((A.at_state t).stage.tied.stable A.min).primary.flip A.min.degree_le)).1

theorem moving : l ∈ movingHighs t.val.state M W := by
  have mem : l ∈ actualRows G A.p A.D A.ref X.val := actualRows_in .refl _ d.left
  exact mem_movingHighs.mpr (off_high_iff.mpr ⟨d.tip,
    (A.representative mem (mem_sdiff.mp (d.witness.sub d.tip.1)).1).2.1⟩)

theorem index : t.val.rows X.val = anchors G t.val.state.B l :=
  A.row_eq ⟨M,_,W,d.witness,d.moving⟩ d.left

theorem apart : ¬ G.Adj l b := by
  intro e
  have w := d.witness.enlarge (show A.H t \ A.D ⊆ A.H t from sdiff_subset)
  have h := ((A.at_state t).stage.tied.stable A.min).primary.flip
  have sat := (w.saturated h (A.min.degree_le _) d.tip.1 d.tip.2.ge).2.2.1
  have hit : b ∈ anchors G (A.H t) l := mem_anchors.mpr ⟨w.sub d.triangle.hy,e⟩
  exact d.triangle.missing (mem_anchors.mp (sat.symm ▸ hit : b ∈ anchors M W l)).2

theorem distinct : X ≠ Y := by
  rintro rfl
  exact d.apart ((A.ref_four X).four.isClique d.left d.right d.triangle.ne)

theorem old (hu : u ∈ U) : u ∈ A.ref.state.H := by
  apply (A.joint.base.tied.filled u).resolve_left
  intro ub
  have first : Mobile G A.p A.D A.ref l :=
    ⟨_,(A.at_state t).path,(mem_sdiff.mp (d.witness.sub d.triangle.hx)).1⟩
  have last : Mobile G A.p A.D A.ref b :=
    ⟨_,(A.at_state t).path,(mem_sdiff.mp (d.witness.sub d.triangle.hy)).1⟩
  exact d.distinct (A.one_index
    (A.joint.base.mobile_full A.min (A.ref_four X) d.left first ub
      (d.witness.edges (d.triangle.first _ hu)))
    (A.joint.base.mobile_full A.min (A.ref_four Y) d.right last ub
      (d.witness.edges (d.triangle.second _ hu))))

theorem fixed (hu : u ∈ U) (s : A.State) : u ∈ A.H s \ A.D := by
  have h := mem_sdiff.mp (d.witness.sub (mem_filter.mp (d.triangle.low hu)).1)
  have eq := (A.fixed t).trans (A.fixed s).symm
  have here : u ∈ A.H t \ A.ref.state.B :=
    mem_sdiff.mpr ⟨h.1,disjoint_right.mp (A.joint.base.tied.stable A.min).primary.disj (d.old hu)⟩
  rw [eq] at here
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp here).1,h.2⟩

theorem off (hu : u ∈ U) : Off t.val.state.right u := by
  intro i R z lab ur
  have h := (A.at_state t).stage.tied.stable A.min
  have recd := h.right.label _ _ _ lab
  have lo := (off_high_iff.mp (mem_movingHighs.mp d.moving)).2
  have bo := (off_high_iff.mp (mem_movingHighs.mp d.swap.moving)).2
  have lr : l ∉ R := lo i R z lab
  have br : b ∉ R := bo i R z lab
  have w := d.witness.enlarge (show A.H t \ A.D ⊆ A.H t from sdiff_subset)
  have combine {v} (vt : v ∈ U) (vr : v ∈ R) :
      cyclicRows G (A.H t) v = insert l (insert b (R.erase v)) := by
    have vw := (mem_filter.mp (d.triangle.low vt)).1
    have sub := witness_cycles w vw
    have count := (cyclic_bounds A.min h.primary.flip w vw).2
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (sub (mem_anchors.mpr ⟨d.triangle.hx,w.edges (d.triangle.first _ vt).symm⟩))
        (insert_subset (sub (mem_anchors.mpr ⟨d.triangle.hy,w.edges (d.triangle.second _ vt).symm⟩))
          (four_cyclic recd.four recd.sub vr))
    rw [card_insert_of_notMem (by simp [d.triangle.ne,lr]),card_insert_of_notMem
      (fun h => br (mem_erase.mp h).2),card_erase_of_mem vr,recd.four.card_eq]
    exact count
  have sub : U ⊆ R := by
    intro v hv
    by_cases eq : u = v
    · exact eq ▸ ur
    have hit := witness_cycles w (mem_filter.mp (d.triangle.low hu)).1
      (mem_anchors.mpr ⟨(mem_filter.mp (d.triangle.low hv)).1,w.edges (d.triangle.clique _ hu _ hv eq)⟩)
    rw [combine hu ur] at hit
    exact (mem_erase.mp ((mem_insert.mp ((mem_insert.mp hit).resolve_left
      (d.triangle.first _ hv).ne.symm)).resolve_left (d.triangle.second _ hv).ne.symm)).2
  apply recd.no_three_gain A.min h.primary.flip (A.at_state t).stage.tied.filled.flip sub d.triangle.size
  intro v hv
  apply (cyclic_five A.min h.primary.flip w (mem_filter.mp (d.triangle.low hv)).1 _).1
  rw [combine hv (sub hv),card_insert_of_notMem (by simp [d.triangle.ne,lr]),card_insert_of_notMem
    (fun h => br (mem_erase.mp h).2),card_erase_of_mem (sub hv),recd.four.card_eq]

end Display
end BK9.V3.Histories
