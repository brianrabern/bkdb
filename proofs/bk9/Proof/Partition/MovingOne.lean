import Partition.MovingFive

/-! # A353 v2 XIII §1. Only one alternative can be outside the
reference four when exactly one candidate is on H -/

namespace BK9.V3.Partition
open Finset Relation Static HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {p : Position V} {D I W : Finset V}
  {l k : Lift V} {x y : V}

theorem Joint.pool_occupied (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W)
    (eq : k.rows I = anchors G k.state.B x) :
    movingPool G p l I ∩ k.state.H = l.rows I \ k.rows I := by
  have f := (j.moving_index m w hx eq).1.index m j.stage
  have dis := (j.stage.tied.stable m).primary.disj
  refine Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨pool,own⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨movingPool_sub pool,fun h => disjoint_left.mp dis (f.sub h) own⟩
  intro y hy
  obtain ⟨row,out⟩ := mem_sdiff.mp hy
  have mem := actualRows_in j.back I row
  have own := (j.stage.tied.filled y).resolve_left fun h => out (j.stage.occupant m f mem h)
  refine mem_inter.mpr ⟨?_,own⟩
  by_cases big : Large G x
  · rw [(j.pool_at m w hx eq).1 big]; exact row
  rw [(j.pool_at m w hx eq).2 big]
  have off := (off_high_iff.mp (mem_movingHighs.mp hx)).2
  have o := (j.stage.representative m f eq off .refl mem own).2.2
  exact mem_inter.mpr ⟨row,mem_options.mpr (o fun b =>
    big ((j.pool_large_iff m w hx eq).mp ⟨_,row,b⟩))⟩

theorem Joint.moving_options (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W)
    (eq : k.rows I = anchors G k.state.B x) :
    (movingCarrier G l I ∩ options G p k.state) \ k.state.H =
      anchors G k.state.B x ∩ options G p k.state := by
  have f := (j.moving_index m w hx eq).1.index m j.stage
  rw [j.carrier_current m w hx eq,← eq,← j.stage.carrier_four m f]
  ext v
  simp only [mem_sdiff,mem_inter]
  tauto

theorem Joint.moving_one (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W)
    (eq : k.rows I = anchors G k.state.B x) (small : ¬ Large G x)
    (one : (movingPool G p l I ∩ k.state.H).card = 1) :
    2 ≤ ((movingCarrier G l I ∩ options G p k.state) \ k.state.H).card ∧
      (((movingCarrier G l I ∩ options G p k.state) \ k.state.H) \ l.rows I).card ≤ 1 := by
  have f := (j.moving_index m w hx eq).1.index m j.stage
  rw [j.moving_options m w hx eq]
  refine ⟨(j.moving_departure m w hx small).2,?_⟩
  rw [← eq]
  apply (card_le_card (sdiff_subset_sdiff (inter_subset_left) (Subset.refl _))).trans
  rw [j.pool_occupied m w hx eq] at one
  have a := card_sdiff_add_card_inter (l.rows I) (k.rows I)
  have b := card_sdiff_add_card_inter (k.rows I) (l.rows I)
  rw [(f.walk m j.back).1.four.card_eq,inter_comm] at a
  rw [f.four.card_eq] at b
  omega

end BK9.V3.Partition
