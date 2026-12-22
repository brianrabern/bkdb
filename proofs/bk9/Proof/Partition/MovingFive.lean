import Partition.FiveOptions

/-! # A353 v2 VIII §5. Two joint-reference candidates on H force five options -/

namespace BK9.V3.Partition
open Finset Relation Static HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {p : Position V} {D I W : Finset V}
  {l k : Lift V} {x y : V}

theorem Joint.moving_departure (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W)
    (small : ¬ Large G x) : Departure G k.state x ∧
      2 ≤ (anchors G k.state.B x ∩ options G p k.state).card := by
  obtain ⟨hi,off⟩ := off_high_iff.mp (mem_movingHighs.mp hx)
  have h : High G k.state.H x := ⟨J,W,w.enlarge sdiff_subset,hi.1,_,hi.2.ge⟩
  have d : Departure G k.state x :=
    ⟨h.mem,small,off,h.saves m (j.stage.tied.stable m).primary.flip⟩
  exact ⟨d,d.high_two m j.stage.tied h⟩

theorem Joint.moving_five (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W)
    (eq : k.rows I = anchors G k.state.B x) (small : ¬ Large G x)
    (two : (movingPool G p l I ∩ k.state.H).card = 2) :
    5 ≤ (movingCarrier G l I ∩ options G p k.state).card := by
  let T := movingPool G p l I ∩ k.state.H
  obtain ⟨d,many⟩ := j.moving_departure m w hx small
  have b := j.stage.tied.toBest
  obtain ⟨i,a⟩ := d.activation m b
  have path : ReflTransGen (Restricted G p) k.state (k.state.vacate x) :=
    .single (d.delete m b)
  have chosen := j.stage.tied.toChosen
  have c := chosen.reached path
  have lab : ∃ z, k.state.left i = some (k.rows I,z) := by rw [eq]; exact a.label
  obtain ⟨z,old⟩ := Histories.carry_label m j.back lab
  have ref : l.rows I ⊆ actual G p i := actual_in j.base.tied.path old
  have sub : T ⊆ l.rows I := inter_subset_left.trans movingPool_sub
  have opt : T ⊆ options G p k.state := by
    unfold T
    rw [(j.pool_at m w hx eq).2 small]
    exact inter_subset_left.trans inter_subset_right
  have f := (j.moving_index m w hx eq).1.index m j.stage
  have carry := j.stage.carrier_actual m f eq d.off j.back
  have inc : anchors G k.state.B x ∪ T ⊆ movingCarrier G l I := by
    rw [← eq]
    exact (union_subset (actualRows_in .refl I) (sub.trans (actualRows_in j.back I))).trans carry
  apply le_trans _ (card_le_card (inter_subset_inter inc (Subset.refl _)))
  rw [chosen.options_eq path] at opt many ⊢
  refine a.five_options m c two ((b.stable m).primary.disj.mono_right inter_subset_right)
    (sub.trans ref) opt many ?_
  intro six y hit
  obtain ⟨xx,_,inside⟩ := a.reference m c.toBest
  have hi := (mem_movingHighs.mp hx).1
  exact (w.enlarge sdiff_subset).high_permission m j.stage.tied hi.1 hi.2.ge
    small six xx inside hit

end BK9.V3.Partition
