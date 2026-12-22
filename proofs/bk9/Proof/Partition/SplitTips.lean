import Partition.TipTie

/-! # A353 v2 VI §4. A high in a broken eight forces both tips onto H -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] {x y a b : V} {F H W : Finset V} {p q : Position V}

theorem Large.off (large : Large G x) (m : Reverse.Minimum G) {L : Book V}
    (well : Well G H L) : Off L x :=
  fun _ _ _ lab h => (well.label _ _ _ lab).nonlarge m h large

variable [DecidableRel J.Adj]

theorem Broken.tip_inside (d : Broken G F a b) (m : Reverse.Minimum G)
    (t : Tied G p q) (w : Witness G q.H J W) (hx : x ∈ W)
    (high : 5 ≤ degIn J W x) (xf : x ∈ F) : a ∈ W := by
  have g := t.stable m
  have h := g.primary.flip
  obtain ⟨save,_,same,four⟩ := w.saturated h (m.degree_le _) hx high
  have xa := (d.left _ xf).symm
  have xb := (d.right _ xf).symm
  have ah : a ∈ q.H := by
    by_contra out
    have ap : a ∈ anchors G q.B x := mem_anchors.mpr ⟨(t.filled a).resolve_right out,xa⟩
    have bp : b ∉ anchors G q.B x := fun hit => d.nonedge (four.isClique ap hit d.ne)
    have bh : b ∈ q.H := (t.filled b).resolve_left fun bb => bp (mem_anchors.mpr ⟨bb,xb⟩)
    have bw : b ∈ W := (mem_anchors.mp (show b ∈ anchors J W x by
      rw [same]; exact mem_anchors.mpr ⟨bh,xb⟩)).1
    have inc := h.large_inside m (w.sub hx) (d.large xf) save (d.piece m)
      (mem_union_left _ xf)
    have cnt := h.large_isolated m (w.sub hx) (d.large xf) save
    have many : ((anchors G q.B x).erase a).card ≤ degIn G (anchors G q.B x) b := by
      apply card_le_card
      intro v hv
      obtain ⟨ne,vp⟩ := mem_erase.mp hv
      refine mem_anchors.mpr ⟨vp,d.right _ ((mem_union.mp (inc vp)).resolve_right ?_)⟩
      intro mem
      exact bp ((mem_singleton.mp ((mem_insert.mp mem).resolve_left ne)) ▸ vp)
    rw [card_erase_of_mem ap,four.card_eq] at many
    exact w.no_partial m t bw (.inl (d.symm.tip.off m g.right)) cnt four
      (fun c => d.nonedge (c _ ap).symm) (le_trans (by decide : 2 ≤ 4 - 1) many)
  exact (mem_anchors.mp (show a ∈ anchors J W x by
    rw [same]; exact mem_anchors.mpr ⟨ah,xa⟩)).1

theorem Broken.tip_low (d : Broken G F a b) (m : Reverse.Minimum G)
    (t : Tied G p q) (w : Witness G q.H J W) (ha : a ∈ W) :
    degIn J W a = 4 ∧ ∀ u ∈ W, G.Adj a u → J.Adj a u := by
  have h := (t.stable m).primary.flip
  have bad := d.tip_not_five m t (w.sub ha)
  constructor
  · have low := w.critical.min_degree ha
    have hi : ¬ 5 ≤ degIn J W a :=
      fun high => bad (w.saturated h (m.degree_le _) ha high).1
    omega
  intro u hu adj
  by_contra miss
  exact bad (w.omitted h (m.degree_le _) ha hu adj miss).2.2.1

theorem Broken.side (d : Broken G F a b) (m : Reverse.Minimum G)
    (t : Tied G p q) (w : Witness G q.H J W) (hx : x ∈ W)
    (high : 5 ≤ degIn J W x) (xf : x ∈ F) :
    TipSide G q.B (anchors G q.B x) a b ∧ anchors G q.B x ⊆ F := by
  have h := (t.stable m).primary.flip
  obtain ⟨save,_,_,four⟩ := w.saturated h (m.degree_le _) hx high
  have ah := w.sub (d.tip_inside m t w hx high xf)
  have bh := w.sub (d.symm.tip_inside m t w hx high xf)
  have out := disjoint_left.mp h.disj ah
  have fresh := disjoint_left.mp h.disj bh
  have inc := h.large_inside m (w.sub hx) (d.large xf) save (d.piece m)
    (mem_union_left _ xf)
  have sub : anchors G q.B x ⊆ F := by
    intro v hv
    have vb := (mem_anchors.mp hv).1
    refine (mem_union.mp (inc hv)).resolve_right ?_
    intro mem
    rcases mem_insert.mp mem with rfl | eq
    · exact out vb
    exact fresh (mem_singleton.mp eq ▸ vb)
  exact ⟨⟨four,h.large_isolated m (w.sub hx) (d.large xf) save,
    fun _ h => d.left _ (sub h),fun _ h => d.right _ (sub h),out,fresh,d.ne,d.nonedge⟩,sub⟩

end BK9.V3.Partition
