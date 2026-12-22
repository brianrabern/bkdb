import InactiveAgreementLabels
import DirectParent

/-! # XIV §1. Protected displays from an actual terminal reduction -/

namespace BK9.V3.Partition
open Finset HighLabels Direct
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D A B Q R : Finset V}
  {x y z u v a b i w : V} {p q : Position V}
  {K : SimpleGraph V} [DecidableRel K.Adj] {t : V → Finset V} {f : V → V}

structure FrameTip (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (p q : Position V) (D W A : Finset V) (x y w : V) : Prop where
  min : Reverse.Minimum G
  tied : Tied G p q
  descent : Descent G J q D W
  term : LowTriangle J W A x y
  high : HighAt J W x
  mate : HighAt J W y
  record : ∃ i, q.right i = some (insert x A,w)

theorem Descent.frame_tip (d : Descent G J q D W) (m : Reverse.Minimum G) (h : Tied G p q)
    (r : ProtectedReduction J W (protectedFours q J W) t f K R)
    (hx : x ∈ protectedSet J W (protectedFours q J W)) :
    ∃ w, FrameTip G J p q D W (t x) x (f x) w := by
  obtain ⟨a,b⟩ := r.label x hx
  obtain ⟨i,w,lab⟩ := (mem_protectedFours.mp a).1
  exact ⟨w,m,h,d,r.family.terminal x hx,(protected_iff.mp hx).1,b.1,i,lab⟩

namespace FrameTip
variable (h : FrameTip G J p q D W A x y w)
include h

theorem stable : Stable G q := h.tied.stable h.min

theorem full : Witness G q.H J W := h.descent.witness.enlarge sdiff_subset

theorem tip_high : High G q.H x := ⟨J,W,h.full,h.high.1,_,h.high.2.ge⟩

theorem mate_high : High G q.H y := ⟨J,W,h.full,h.mate.1,_,h.mate.2.ge⟩

theorem marked {i} (lab : q.right i = some (insert x A,w)) :
    Protected G q.flip i x (insert x A) :=
  ⟨h.tied.filled.flip,h.tip_high,⟨w,lab⟩,mem_insert_self ..⟩

theorem chosen : Completes G (insert x A) w := by
  obtain ⟨i,lab⟩ := h.record
  exact (h.stable.right.label _ _ _ lab).record

theorem paired : Paired G (insert x A) (anchors G q.B x) x w := by
  obtain ⟨i,lab⟩ := h.record
  exact (h.marked lab).paired h.min h.stable.flip.toGood h.chosen

theorem rows : insert x A ⊆ q.H := by
  obtain ⟨i,lab⟩ := h.record
  exact (h.stable.right.label _ _ _ lab).sub

theorem saturation : anchors J W x = anchors G q.H x :=
  (h.full.saturated h.stable.primary.flip (h.min.degree_le _) h.high.1 h.high.2.ge).2.2.1

theorem agrees (hv : v ∈ q.H) (e : G.Adj x v) : v ∈ W ∧ J.Adj x v := by
  apply mem_anchors.mp
  rw [h.saturation]
  exact mem_anchors.mpr ⟨hv,e⟩

theorem clean (hv : v ∈ W) (out : v ∉ insert x (insert y A)) (hu : u ∈ A) :
    ¬ G.Adj u v := by
  intro e
  obtain ⟨i,lab⟩ := h.record
  have no : ¬ J.Adj u v := by
    intro edge
    have k := mem_anchors.mpr ⟨hv,edge⟩
    rw [h.term.neighbors hu] at k
    exact out (mem_erase.mp k).2
  have low := (mem_filter.mp (h.term.low hu)).1
  have save := (h.full.omitted h.stable.primary.flip (h.min.degree_le _) low hv e no).2.2.1
  exact (h.marked lab).mate_no_save h.min h.stable (mem_insert_of_mem hu)
    (h.term.first u hu).ne.symm save

theorem second (hp : Completes G (anchors G q.B x) v) (ne : v ≠ x) :
    Double G (insert x A) (anchors G q.B x) x w v := ⟨h.paired,hp,ne⟩

theorem nontransfer (ha : a ∈ A) : ¬ Completes G (anchors G q.B x) a := by
  intro hit
  obtain ⟨i,lab⟩ := h.record
  exact h.stable.flip.no_transfer h.min (h.marked lab)
    (h.second hit (h.term.first _ ha).ne.symm) (mem_insert_of_mem ha)

theorem hits_four {v} (hi : High G q.H v) (hu : u ∈ anchors G q.B x) (e : G.Adj v u) :
    anchors G q.B x = anchors G q.B v :=
  h.stable.primary.flip.opp_coincide h.min.degree_le hi.mem
    (hi.saves h.min h.stable.primary.flip) (filter_subset ..) h.paired.right hu e

theorem mate_misses (hu : u ∈ anchors G q.B x) : ¬ G.Adj y u := by
  intro e
  have hit : Completes G (anchors G q.B x) y := by
    rw [h.hits_four h.mate_high hu e]
    exact fun _ h => (mem_anchors.mp h).2
  exact h.term.missing (h.agrees h.mate_high.mem ((h.second hit h.term.ne.symm).sees h.min).symm).2

end FrameTip
end BK9.V3.Partition
