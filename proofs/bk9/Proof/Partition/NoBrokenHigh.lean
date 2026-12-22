import Partition.ReturnUniversal

/-! # A353 v2 VI §4. No witness high lies in an actual missing-edge eight -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] {a b x y : V} {F P H W : Finset V} {p q : Position V}

variable [DecidableRel J.Adj]

theorem Witness.tip_count_four (w : Witness G H J W) (free : Free G H)
    (ha : a ∈ W) (hb : b ∈ W) (diff : a ≠ b) (miss : ¬ G.Adj a b)
    (ca : degIn G H a = 4) (cb : degIn G H b = 4)
    (hx : x ∈ W \ {a,b}) (yx : G.Adj y x) :
    (counted G (insert y (H \ {a,b}))).card ≤ (counted G H).card := by
  have bound (v : V) (eq : degIn G H v = 4) :
      degIn J W v + degIn G (H \ W) v ≤ 4 := by
    have lo : degIn J W v ≤ degIn G W v := card_le_card (w.anchors_le v)
    rw [← union_sdiff_of_subset w.sub,degIn_union disjoint_sdiff] at eq
    omega
  have := bound _ ca
  have := bound _ cb
  have num := w.tip_count free ha hb diff miss (by omega) (by omega) hx yx
  omega

theorem Witness.no_tip_pair (w : Witness G q.H J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (s : TipSide G q.B P a b)
    (ha : a ∈ W) (hb : b ∈ W) (hx : x ∈ W \ {a,b})
    (la : Large G a) (lb : Large G b) (ly : Large G y)
    (yp : y ∈ P) (yx : G.Adj y x) (free : Free G (insert y (q.H \ {a,b}))) : False := by
  have g := t.stable m
  have h := g.primary.flip
  obtain ⟨aa,ja,ca⟩ := w.tip_degrees h (m.degree_le _) ha s.sub s.four s.left
  obtain ⟨bb,jb,cb⟩ := w.tip_degrees h (m.degree_le _) hb s.sub s.four s.right
  have saving := w.tip_saving h.left ha hb s.diff s.miss (by omega) (by omega) hx yx
    (disjoint_right.mp h.disj (s.sub yp)) (s.return_degree m h.disj yp)
  have result := s.compare h t.filled.flip yp free saving (aa.trans ja) (bb.trans jb) ca cb
  have after := t.filled.flip.send_tips (p := y) (a := a) (b := b)
  have same := result.gain
  have gain := result.save
  have left : Keeps q.left (receive q.B y a b) := by
    intro i U z lab u hu
    exact mem_insert_of_mem (mem_insert_of_mem (((g.left.erase (ly.off m g.left)).label
      i U z lab).sub hu))
  have right : Keeps q.right (insert y (q.H \ {a,b})) := by
    intro i U z lab u hu
    have ua : u ≠ a := fun e => la.off m g.right i U z lab (e ▸ hu)
    have ub : u ≠ b := fun e => lb.off m g.right i U z lab (e ▸ hu)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨(g.right.label _ _ _ lab).sub hu,by simp [ua,ub]⟩)
  have cmp := t.compare m result.primary.flip.toValid after.flip (by omega) left right
  have smaller := card_le_card (s.survives yp)
  have count := card_erase_add_one s.whole
  have num := w.tip_count_four h.left ha hb s.diff s.miss result.left result.right hx yx
  unfold componentCount at cmp
  omega

omit [DecidableRel J.Adj] in
theorem Broken.no_high (d : Broken G F a b) (m : Reverse.Minimum G)
    (t : Tied G p q) (member : x ∈ F ∪ {a,b}) : ¬ High G q.H x := by
  intro high
  have h := (t.stable m).primary.flip
  have xf := (mem_union.mp member).resolve_right (by
    intro pair
    rcases mem_insert.mp pair with rfl | e
    · exact d.tip_not_five m t high.mem (high.saves m h)
    rw [mem_singleton.mp e] at high
    exact d.symm.tip_not_five m t high.mem (high.saves m h))
  obtain ⟨J,W,w,hx,dJ,hi⟩ := high
  obtain ⟨s,sub⟩ := d.side m t w hx hi xf
  obtain ⟨y,yp⟩ := card_pos.mp (show 0 < (anchors G q.B x).card by rw [s.four.card_eq]; decide)
  have off := disjoint_left.mp d.toDisplay.disjoint xf
  exact w.no_tip_pair m t s (d.tip_inside m t w hx hi xf) (d.symm.tip_inside m t w hx hi xf)
    (mem_sdiff.mpr ⟨hx,off⟩) d.tip d.symm.tip (d.large (sub yp)) yp (mem_anchors.mp yp).2.symm
    (d.return_free m h s sub yp)

end BK9.V3.Partition
