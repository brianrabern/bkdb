import FramesWing

/-! # XIV §1. When two displayed opposite fours meet -/

namespace BK9.V3.Partition
open Finset HighLabels Direct
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D A B Q R : Finset V}
  {x y z u v a b i w : V} {p q : Position V}
  {K : SimpleGraph V} [DecidableRel K.Adj] {t : V → Finset V} {f : V → V}

namespace FrameTip
variable (h : FrameTip G J p q D W A x y w)
include h

theorem display_sub : display A x y ⊆ q.H := h.term.sub.trans h.full.sub


theorem internal (hv : v ∈ q.H) (hv' : v ∈ h.frame.block) : v ∈ display A x y := by
  rw [h.block] at hv'
  exact (mem_union.mp hv').resolve_right fun k =>
    disjoint_right.mp h.stable.primary.disj hv (mem_anchors.mp k).1

theorem normalized (i : v ∈ h.frame.E h.frame.w) : v ∈ q.H :=
  (mem_sdiff.mp (mem_anchors.mp i).1).1

theorem outer_low (i : v ∈ h.frame.E x) : v ∈ W ∧ J.Adj x v := by
  rw [h.positioned.exterior] at i
  obtain ⟨k,e⟩ := mem_anchors.mp i
  exact ⟨(mem_sdiff.mp k).1,e⟩

variable (g : FrameTip G J p q D W B b z a)
include g

theorem away (diff : h.frame.E x ≠ h.frame.E h.frame.w) : Away h.frame g.frame := by
  intro u hu k
  have hit := g.internal (h.normalized hu) k
  have no := h.no_high_exit diff hu
  rcases mem_insert.mp hit with rfl | e
  · exact (no g.high).elim
  exact (mem_insert.mp e).resolve_left (fun eq => no (eq.symm ▸ g.mate))

theorem block_disjoint (dis : Disjoint (display A x y) (display B b z))
    (diff : anchors G q.B x ≠ anchors G q.B b) : Disjoint h.frame.block g.frame.block := by
  rw [h.block,g.block]
  refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨dis,?_⟩,
    disjoint_union_right.mpr ⟨?_,?_⟩⟩
  · exact h.stable.primary.disj.symm.mono h.display_sub (filter_subset ..)
  · exact h.stable.primary.disj.mono (filter_subset ..) g.display_sub
  exact disjoint_left.mpr (fun _ u v => diff (h.hits_four g.tip_high u (mem_anchors.mp v).2))

theorem same_fours (ne : x ≠ b) (same : anchors G q.B x = anchors G q.B b) :
    J.Adj x b ∧ Wing h.frame b ∧ Wing g.frame x ∧
      g.frame.w ∈ h.frame.B ∧ g.frame.B ⊆ h.frame.block := by
  obtain ⟨e,_,edge,hb⟩ := h.same_node g.high ne.symm same
  obtain ⟨d,_,_,gx⟩ := g.same_node h.high ne same.symm
  have diff : w ≠ a := e.distinct d h.min h.tied h.tip_high g.tip_high ne
  have only : Double G (insert x A) (anchors G q.B x) x w b :=
    h.second (by rw [same];exact g.paired.xp) ne.symm
  refine ⟨edge,hb,gx,?_,?_⟩
  · exact mem_sdiff.mpr ⟨(show a ∈ anchors G q.B x by rw [same];exact g.paired.wp),
      fun k => diff (only.unique_left h.min (mem_completions.mp k)).symm⟩
  rw [h.block,same]
  exact sdiff_subset.trans subset_union_right

theorem split (dis : Disjoint (display A x y) (display B b z)) :
    Disjoint h.frame.block g.frame.block ∨
      J.Adj x b ∧ Wing h.frame b ∧ Wing g.frame x ∧
      g.frame.w ∈ h.frame.B ∧ g.frame.B ⊆ h.frame.block := by
  by_cases same : anchors G q.B x = anchors G q.B b
  · have ne : x ≠ b := by
      intro eq
      exact disjoint_left.mp dis (mem_insert_self ..) (mem_insert.mpr (.inl eq))
    exact .inr (h.same_fours g ne same)
  exact .inl (h.block_disjoint g dis same)

end FrameTip
end BK9.V3.Partition
