import ThreeTipsExchange
import Partition.Stable

/-! A353 v2 VIII §5. Two further completions meeting a nonlarge high.
No joint-reference or transport hypothesis is needed. -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {H B P W : Finset V} {x a b u : V} {q : Position V}

omit [Fintype V] [DecidableRel G.Adj] in
theorem pair_nonedge (four : G.IsNClique 4 P) (xp : Completes G P x) (small : ¬ Large G x)
    (ca : Completes G (insert x P) a) (cb : Completes G (insert x P) b) : ¬ G.Adj a b := by
  intro e
  have last : Completes G (insert b (insert x P)) a := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact e
    exact ca v h
  exact small ⟨_,((four.insert xp).insert cb).insert last,by simp⟩

/-- H5 makes a pair of tips exact. No assumption that all completions
of the four see x is needed for this inference. -/
theorem High.exact_pair (hi : High G H x) (h : Primary G H B)
    (fill : Filled H B) (m : Reverse.Minimum G) (small : ¬ Large G x)
    (ca : Completes G (insert x (anchors G B x)) a)
    (cb : Completes G (insert x (anchors G B x)) b) (diff : a ≠ b) :
    TwoTips G (anchors G B x) x a b := by
  have four := hi.four m h
  have xp : Completes G (anchors G B x) x := fun _ hv => (mem_anchors.mp hv).2
  have five := four.insert xp
  refine ⟨four,xp,⟨fun _ i _ j => five.isClique i j,by rw [five.card_eq];decide,
    diff,pair_nonedge four xp small ca cb,ca,cb⟩,?_⟩
  intro u cu
  by_contra! bad
  have all (v) (hv : v ∈ ({u,a,b} : Finset V)) :
      Completes G (insert x (anchors G B x)) v := by
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  apply hi.no_three_tips h fill m {u,a,b}
  exact ⟨five,by rw [card_insert_of_notMem (by simp [bad]),card_pair diff],
    fun _ i _ j => pair_nonedge four xp small (all _ i) (all _ j),all⟩

/-- Any additional completion at a labelled high limits the opposite
support to the six in Double.supports. -/
theorem High.off_pair (hi : High G q.H x) (m : Reverse.Minimum G)
    (g : Good G q) (fill : Filled q.H q.B)
    (tips : TwoTips G (anchors G q.B x) x a b) : Off q.right x := by
  intro i R z lab xr
  have prot : Protected G q.flip i x R := ⟨fill,hi,⟨z,lab⟩,xr⟩
  have c := (g.right.label _ _ _ lab).record
  have d : Double G R (anchors G q.B x) x z a :=
    ⟨prot.paired m g.flip c,tips.left,tips.ax.ne⟩
  exact (d.exact_right m tips.right).elim tips.bx.ne tips.display.ne.symm

theorem Stable.pair_label (g : Stable G q) (m : Reverse.Minimum G)
    (fill : Filled q.H q.B) (hi : High G q.H x) (small : ¬ Large G x)
    (tips : TwoTips G (anchors G q.B x) x a b) :
    Off q.right x ∧ (¬ Off q.right a ∨ ¬ Off q.right b) := by
  have off := hi.off_pair m g.toGood fill tips
  have c : Candidate G q.flip x a b := ⟨hi,fill,off,small,tips⟩
  exact ⟨off,not_and_or.mp (g.flip.no_shrink m c)⟩

/-- Witness version of the primary comparison. Both tips are saturated
lows, with one extra contact on B, necessarily outside counted trees. -/
theorem Witness.independent_pair (w : Witness G H J W) (h : Primary G H B)
    (fill : Filled H B) (m : Reverse.Minimum G) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (small : ¬ Large G x) (ca : Completes G (insert x (anchors G B x)) a)
    (cb : Completes G (insert x (anchors G B x)) b) (diff : a ≠ b) :
    TwoTips G (anchors G B x) x a b ∧ a ∈ lowPart J 4 W ∧ b ∈ lowPart J 4 W ∧
    ∃ u ∈ anchors G B x, TipResult G H B (anchors G B x) a b u := by
  have hi : High G H x := ⟨J,W,w,hx,_,high⟩
  have tips := hi.exact_pair h fill m small ca cb diff
  obtain ⟨u,hu,safe⟩ := tips.choose m
  obtain ⟨res,ha,hb,da,db⟩ := w.compare_tips h fill m hx high tips hu safe
  exact ⟨tips,mem_filter.mpr ⟨ha,da⟩,mem_filter.mpr ⟨hb,db⟩,u,hu,res⟩

end BK9.V3.Partition
