import ClosedTriangle

/-! # Splitting a terminal triangle produces a blocked graph -/

namespace BK9.V3.LowTriangle
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T U : Finset V} {x y a b : V}
    [DecidableRel (reduced G S T x y).Adj]
    (d : LowTriangle G S T x y) (h : CriticalOn G S) (cap : ∀ v ∈ S, degIn G S v ≤ 5)
    (c : HighClusters G S)
    (child : LowSplitOn (reduced G S T x y) (insert x (rest S T x y)))
    (t : LowTriangle (reduced G S T x y) (insert x (rest S T x y)) U a b)
    (xt : x ∈ U)
include d h cap c child t xt

theorem split_triangle : S.card = 13 ∧ Blocked G S := by
  classical
  have j := d.reverse_join h
  have small := t.closed_order (d.critical h) child (d.cap h cap)
    (d.cluster_reduce h cap c) xt (d.split_closed h cap c)
  have count := d.size_reduction h
  have parent : S.card = 13 := by omega
  refine ⟨parent,?_⟩
  intro w low closed
  rcases d.low_cases h cap low with wt | wr
  · have := d.closed_order h (.split d h cap child) cap c wt closed
    omega
  obtain ⟨dx,dy⟩ := d.tip_high h cap
  have oldLow : w ∈ lowPart (reduced G S T x y) 4 (insert x (rest S T x y)) :=
    mem_filter.mpr ⟨mem_insert_of_mem wr,(j.deg_split_interior wr).symm.trans (mem_filter.mp low).2⟩
  obtain ⟨z,hz,e⟩ := child.low_sees_high (by omega) _ oldLow
  have forced {u} (hu : HighAt (reduced G S T x y) (insert x (rest S T x y)) u)
      (wu : (reduced G S T x y).Adj w u) (xu : (reduced G S T x y).Adj x u) :
      (G.Adj x w ∧ G.Adj x u) ∨ (G.Adj y w ∧ G.Adj y u) := by
    obtain ⟨ur,hi⟩ := (d.reduced_high h cap).mp hu
    have adj := (j.interior _ wr _ ur).mp wu
    rcases (j.split _ ur).mp xu with f | f
    · exact .inl ⟨(closed _ _ hi dx adj f.symm).symm,f⟩
    · exact .inr ⟨(closed _ _ hi dy adj f.symm).symm,f⟩
  have xz : (reduced G S T x y).Adj x z := by
    rcases t.nine_high (d.critical h) small hz with rfl | rfl
    · exact (t.first _ xt).symm
    · exact (t.second _ xt).symm
  have xw : (reduced G S T x y).Adj x w :=
    (j.split _ wr).mpr ((forced hz e xz).imp And.left And.left)
  have wt : w ∈ U := by
    have mem : w ∈ anchors (reduced G S T x y) (insert x (rest S T x y)) x := mem_anchors.mpr ⟨mem_insert_of_mem wr,xw⟩
    rw [t.neighbors xt] at mem
    have inc := (mem_erase.mp mem).2
    simp only [mem_insert] at inc
    obtain ⟨da,db⟩ := t.tip_high (d.critical h) (d.cap h cap)
    have := (mem_filter.mp oldLow).2
    rcases inc with rfl | rfl | k
    · have := da.2; omega
    · have := db.2; omega
    · exact k
  obtain ⟨ha,hb⟩ := t.tip_high (d.critical h) (d.cap h cap)
  obtain ⟨ar,da⟩ := (d.reduced_high h cap).mp ha
  obtain ⟨br,db⟩ := (d.reduced_high h cap).mp hb
  have miss : ¬ G.Adj a b := mt (j.interior _ ar _ br).mpr t.missing
  rcases forced ha (t.first _ wt).symm (t.first _ xt).symm with p | p <;>
    rcases forced hb (t.second _ wt).symm (t.second _ xt).symm with q | q
  · exact miss (c _ _ _ da db dx t.ne p.2.symm q.2.symm)
  · exact j.separate _ wr p.1 q.1
  · exact j.separate _ wr q.1 p.1
  · exact miss (c _ _ _ da db dy t.ne p.2.symm q.2.symm)

end BK9.V3.LowTriangle
