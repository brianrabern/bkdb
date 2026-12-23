import HistoriesSix

/-! XIII §2. Ordinary permission transfers from the moving high to the
fixed row across the common six. The tip itself is already an option. -/
namespace BK9.V3.Histories.Display
open Finset SimpleGraph Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel M.Adj]
  {A : MovingSystem G} {s t : A.State} {W U : Finset V} {l b u y : V}
  {X Y : A.Node} (d : Display A t M W U l b X Y)
  (hu : u ∈ U) (hit : u ∈ movingCarrier G A.ref Y.val)
  (small : ¬ Large G u)
  (gain : cost G (A.H s) = cost G ((A.H s).erase u) + 5)
include d hu hit small

theorem tip_option (s : A.State) : OptionAt G A.p s.val.state b := by
  have j := A.at_state t
  have w := d.witness.enlarge (show A.H t \ A.D ⊆ A.H t from sdiff_subset)
  have eq := (w.saturated (j.stage.tied.stable A.min).primary.flip
    (A.min.degree_le _) d.swap.tip.1 d.swap.tip.2.ge).1
  have dep : Departure G t.val.state b :=
    ⟨w.sub d.swap.tip.1,d.small_tip hu hit small,
      (off_high_iff.mp (mem_movingHighs.mp d.swap.moving)).2,eq⟩
  exact (dep.option A.min j.stage.tied.toBest).before (transit_restricted A.min (A.between s t))

include gain

omit hit in
theorem depart : Departure G s.val.state u :=
  ⟨(mem_sdiff.mp (d.fixed hu s)).1,small,
    (A.at_state t).stage.off_H A.min (A.between t s) (mem_sdiff.mp (d.fixed hu t)).1 (d.off hu),
    gain⟩

theorem permit (hy : y ∈ anchors G s.val.state.B u) :
    Permitted G (insert u (anchors G s.val.state.B u)) y := by
  have j := A.at_state s
  have f := A.four s Y
  have key := gain_index A.min j (A.ref_four Y) (mem_sdiff.mp (d.fixed hu s)).1 gain
    ((d.membership hu s Y).mp hit)
  by_cases eq : y = b
  · subst y
    have dep := d.depart hu small gain
    obtain ⟨i,act⟩ := dep.activation A.min j.stage.tied.toBest
    have path : ReflTransGen (Restricted G A.p) s.val.state (s.val.state.vacate u) :=
      .single (dep.delete A.min j.stage.tied.toBest)
    exact act.option_permission A.min (j.stage.tied.toChosen.reached path) hy
      ((d.tip_option hu hit small s).reached j.stage.tied.toChosen path)
  rw [← key] at hy ⊢
  have row := (mem_insert.mp (d.fits_at hu hit small s hy)).resolve_left eq
  have w := d.witness.enlarge (show A.H t \ A.D ⊆ A.H t from sdiff_subset)
  have six := d.six hu hit
  have before : Permitted G (insert b (t.val.rows Y.val)) y := by
    rw [d.swap.index] at row ⊢
    apply w.high_permission A.min (A.at_state t).stage.tied d.swap.tip.1 d.swap.tip.2.ge
      (d.small_tip hu hit small) six (by simp) _ row
    rw [← d.swap.index]
    exact (subset_insert _ _).trans (subset_insert _ _)
  exact before.transfer A.min six.isClique (subset_insert _ _)
    (insert_subset_insert _ (d.fits_at hu hit small s))
    (f.four.insert ((d.membership hu s Y).mp hit)) (mem_insert_of_mem hy)

theorem ordinary_place :
    ∃ y ∈ A.ref.rows Y.val, y ∈ anchors G s.val.state.B u ∧
      ExtraPlace G A.p s.val.state u y ∧ (b ∉ A.H s → y = b) := by
  have j := A.at_state s
  have dep := d.depart hu small gain
  have key := gain_index A.min j (A.ref_four Y) dep.own gain ((d.membership hu s Y).mp hit)
  have many := dep.two A.min j.stage.tied.toChosen fun _ _ _ _ _ hy =>
    d.permit hu hit small gain hy
  have whole := d.counted hu hit s
  rw [key] at whole
  have ready {z} (opt : OptionAt G A.p s.val.state z) : ExtraPlace G A.p s.val.state u z :=
    .inr ⟨small,dep.off,whole,many,opt⟩
  by_cases out : b ∉ A.H s
  · have bs := j.stage.occupant A.min (A.four s Y) (actualRows_in j.back _ d.right)
      ((j.stage.tied.filled b).resolve_right out)
    exact ⟨b,d.right,key ▸ bs,ready (d.tip_option hu hit small s),fun _ => rfl⟩
  let R := anchors G s.val.state.B u ∩ options G A.p s.val.state
  have cap : (A.ref.rows Y.val ∪ R).card ≤ 5 := by
    have sub : R ⊆ s.val.rows Y.val := by rw [key]; exact inter_subset_left
    have le := card_le_card (union_subset (d.fits_ref hu hit small)
      (sub.trans (d.fits_at hu hit small s)))
    have sz := card_insert_le b (t.val.rows Y.val)
    rw [(A.four t Y).four.card_eq] at sz
    exact le.trans sz
  have count := card_union_add_card_inter (A.ref.rows Y.val) R
  have lo : 2 ≤ R.card := many
  rw [(A.ref_four Y).four.card_eq] at count
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.ref.rows Y.val ∩ R).card by omega)
  obtain ⟨row,r⟩ := mem_inter.mp hy
  obtain ⟨adj,opt⟩ := mem_inter.mp r
  exact ⟨y,row,adj,ready (mem_options.mp opt),fun h => (out h).elim⟩

end BK9.V3.Histories.Display
