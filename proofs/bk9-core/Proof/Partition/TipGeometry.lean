import Partition.TipSide

/-! # A353 v2 V §3. Isolated four and degree estimates for both independent tips -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {H B W P : Finset V} {a b x u : V}

theorem Witness.tip_inside (w : Witness G H J W) (h : Primary G H B) (fill : Filled H B)
    (bound : G.degree x ≤ 9) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (hit : Completes G (anchors G B x) u) (adj : G.Adj u x) : u ∈ W := by
  obtain ⟨_,_,same,p⟩ := w.saturated h bound hx high
  have uh := fill.completion h.right (filter_subset _ _) p hit
  have e : u ∈ anchors J W x := by rw [same]; exact mem_anchors.mpr ⟨uh,adj.symm⟩
  exact (mem_anchors.mp e).1

theorem Witness.tip_side (w : Witness G H J W) (h : Primary G H B) (fill : Filled H B)
    (m : Reverse.Minimum G) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (d : TwoTips G (anchors G B x) x a b) : TipSide G B (anchors G B x) a b := by
  have sub : anchors G B x ⊆ B := filter_subset _ _
  have fresh (u : V) (hit : Completes G (anchors G B x) u) : u ∉ B :=
    fun ub => h.right _ (insert_subset ub sub) (d.four.insert hit)
  refine ⟨d.four,mem_counted.mpr ⟨sub,Tree.node d.four
    ⟨_,d.four.insert d.xp,subset_insert _ _⟩,?_⟩,d.left,d.right,fresh a d.left,fresh b d.right,
    d.display.ne,d.display.nonedge⟩
  intro p hp v vb e
  by_contra out
  have exit : 0 < degIn G (B \ anchors G B x) p :=
    card_pos.mpr ⟨v,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨vb,out⟩,e⟩⟩
  exact d.ax.ne (w.exit_unique h fill m hx high hp exit d.left)

theorem Witness.tip_degrees (w : Witness G H J W) (h : Primary G H B)
    (bound : G.degree u ≤ 9) (hu : u ∈ W)
    (sub : P ⊆ B) (four : G.IsNClique 4 P) (hit : Completes G P u) :
    4 ≤ degIn J W u ∧ degIn J W u ≤ degIn G H u ∧
      degIn G H u + degIn G (B \ P) u ≤ 5 := by
  have count : anchors G P u = P := Subset.antisymm (filter_subset _ _)
    (fun _ hv => mem_anchors.mpr ⟨hv,hit _ hv⟩)
  have eq : degIn G P u = 4 := by rw [degIn,count,four.card_eq]
  have cap := degIn_le_degree (G := G) (H ∪ B) u
  have split : degIn G B u = degIn G P u + degIn G (B \ P) u := by
    rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset sub]
  rw [degIn_union h.disj,split,eq] at cap
  exact ⟨w.critical.min_degree hu,
    (card_le_card (w.anchors_le u)).trans (degIn_mono w.sub u),by omega⟩

theorem Filled.empty (fill : Filled H B) : holes H B = ∅ := by
  exact eq_empty_of_forall_notMem fun x hx => (mem_compl.mp hx) (mem_union.mpr (fill x))

variable {p : V}

omit [Fintype V] [DecidableRel G.Adj] in
theorem Filled.send_tips (fill : Filled H B) :
    Filled (insert p (H \ {a,b})) (receive B p a b) := by
  intro u
  by_cases up : u = p
  · exact Or.inl (mem_insert.mpr (Or.inl up))
  by_cases ua : u = a
  · exact Or.inr (mem_insert.mpr (Or.inl ua))
  by_cases ub : u = b
  · exact Or.inr (mem_insert_of_mem (mem_insert.mpr (Or.inl ub)))
  exact (fill u).imp
    (fun uh => mem_insert_of_mem (mem_sdiff.mpr ⟨uh,by simp [ua,ub]⟩))
    (fun h => mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨up,h⟩)))

omit [Fintype V] [DecidableRel G.Adj] in
theorem TipSide.separate (s : TipSide G B P a b) (hp : p ∈ P) (dis : Disjoint H B) :
    Disjoint (insert p (H \ {a,b})) (receive B p a b) := by
  apply disjoint_insert_left.mpr
  refine ⟨?_,?_⟩
  · simp [receive,(s.left _ hp).ne.symm,(s.right _ hp).ne.symm]
  unfold receive
  exact disjoint_insert_right.mpr ⟨by simp,disjoint_insert_right.mpr
    ⟨by simp,dis.mono sdiff_subset (erase_subset _ _)⟩⟩

end BK9.V3.Partition
