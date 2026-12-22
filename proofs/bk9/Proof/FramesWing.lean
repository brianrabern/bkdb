import FramesPosition
import DirectApart
import ThreeTipsExterior

/-! # XIV §1. The third geometry at a high exterior contact -/

namespace BK9.V3.Partition
open Finset HighLabels Direct
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D A B Q R : Finset V}
  {x y z u v a b i w : V} {p q : Position V}
  {K : SimpleGraph V} [DecidableRel K.Adj] {t : V → Finset V} {f : V → V}

namespace FrameTip
variable (h : FrameTip G J p q D W A x y w)
include h

theorem on_label : x ∈ protectedSet J W (protectedFours q J W) := by
  obtain ⟨i,lab⟩ := h.record
  exact protected_iff.mpr ⟨h.high,fun off => off i _ w lab (mem_insert_self ..)⟩

theorem off_label (hi : HighAt J W v) (ne : v ≠ x) : v ∉ insert x A :=
  fun k => disjoint_left.mp StaticCore.high_low (mem_filter.mpr hi)
    (h.term.low ((mem_insert.mp k).resolve_left ne))

theorem high_hits (hi : HighAt J W v) : High G q.H v :=
  ⟨J,W,h.full,hi.1,_,hi.2.ge⟩

theorem same_node (hi : HighAt J W v) (ne : v ≠ x)
    (same : anchors G q.B x = anchors G q.B v) :
    EdgeTwin G q x w ∧ G.Adj x v ∧ J.Adj x v ∧ Direct.Wing h.frame v := by
  have c : Completes G (anchors G q.B x) v := by
    rw [same]
    exact fun _ h => (mem_anchors.mp h).2
  have d := h.second c ne
  have out := h.off_label hi ne
  obtain ⟨i,lab⟩ := h.record
  have e : EdgeTwin G q x w := ⟨i,_,v,lab,d,out⟩
  have adj := (d.sees h.min).symm
  have vw := h.full.sub hi.1
  have sub : completions G (insert x A) = {w} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_completions.mpr h.chosen))
    exact fun _ a => mem_singleton.mpr (d.unique_left h.min (mem_completions.mp a))
  have t : h.frame.T.card = 2 := by
    change (insert x (completions G (insert x A))).card = 2
    rw [sub];exact card_pair h.frame.ne
  have twins : h.frame.E x = h.frame.E h.frame.w := by
    change anchors G (q.H \ insert x A) x = anchors G (q.H \ insert x A) w
    ext u
    rw [mem_anchors,mem_anchors]
    apply and_congr_right
    intro hu
    exact (e.twins h.min).2 u
      (fun eq => (mem_sdiff.mp hu).2 (mem_insert.mpr (.inl eq)))
      (fun eq => disjoint_left.mp h.stable.primary.disj (mem_anchors.mp h.paired.wp).1
        (eq ▸ (mem_sdiff.mp hu).1))
  exact ⟨e,adj,(h.agrees vw adj).2,⟨t,twins⟩,
    mem_anchors.mpr ⟨mem_sdiff.mpr ⟨vw,out⟩,adj⟩,fun _ b => c _ (mem_sdiff.mp b).1⟩

theorem wing (hi : HighAt J W v) (i : v ∈ h.frame.E x)
    (same : h.frame.E x = h.frame.E h.frame.w) : Direct.Wing h.frame v := by
  have e := (h.frame.ext _ h.frame.other _ (same ▸ i)).1
  have ne := (h.frame.ext _ h.frame.tip _ i).1.ne.symm
  exact (h.same_node hi ne (h.hits_four (h.high_hits hi) h.paired.wp e.symm)).2.2.2

theorem wing_node (hi : HighAt J W v) (g : Direct.Wing h.frame v) :
    anchors G q.B x = anchors G q.B v := by
  have e := (h.frame.ext _ h.frame.other _ (g.twin.same ▸ g.ext)).1
  exact h.hits_four (h.high_hits hi) h.paired.wp e.symm

theorem wing_twin (hi : HighAt J W v) (g : Direct.Wing h.frame v) :
    EdgeTwin G q x w :=
  (h.same_node hi (h.frame.ext _ h.frame.tip _ g.ext).1.ne.symm (h.wing_node hi g)).1

theorem no_high_exit (diff : h.frame.E x ≠ h.frame.E h.frame.w)
    (i : v ∈ h.frame.E h.frame.w) : ¬ HighAt J W v := by
  intro hi
  have e := (h.frame.ext _ h.frame.other _ i).1
  have ne : v ≠ x := fun eq => (h.frame.ext _ h.frame.other _ i).2
    (mem_insert_of_mem (mem_union_left _ (eq.symm ▸ h.frame.tip)))
  have same := h.hits_four (h.high_hits hi) h.paired.wp e.symm
  exact diff (h.same_node hi ne same).2.2.2.twin.same

end FrameTip
end BK9.V3.Partition
