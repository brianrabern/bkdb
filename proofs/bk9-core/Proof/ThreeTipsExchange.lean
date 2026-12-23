import ThreeTipsReturn

/-! A353 v2 XII §1. Exchange the three independent tips with any three rows
of the opposite four. Only the filled primary minimum is used. -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {H B P W Y C : Finset V} {x p : V}

namespace ThreeTips.Display
variable (d : Display G J H B P W Y x)
include d

theorem valid (hp : p ∈ P) :
    Valid G (returned H P Y p) (claw B P Y p) ∧
    Filled (returned H P Y p) (claw B P Y p) := by
  refine ⟨⟨?_,d.return_free hp,d.claw_free hp⟩,?_⟩
  · apply disjoint_left.mpr
    intro u hu hv
    rcases mem_union.mp hu with h | h
    · obtain ⟨n,k⟩ := mem_erase.mp h
      rcases mem_union.mp hv with yt | b
      · exact disjoint_left.mp d.fresh yt (d.sub k)
      exact (mem_sdiff.mp ((mem_insert.mp b).resolve_left n)).2 k
    rcases mem_union.mp hv with yt | b
    · exact (mem_sdiff.mp h).2 yt
    exact disjoint_left.mp d.primary.disj (mem_sdiff.mp h).1 (d.base hp b)
  intro u
  unfold returned claw
  simp only [mem_union,mem_insert,mem_erase,mem_sdiff]
  have := d.fill u
  grind

theorem remains (p : V) : W \ Y ⊆ returned H P Y p :=
  (sdiff_subset_sdiff d.w.sub Subset.rfl).trans subset_union_right

/-- The returning rows all see x. Every new counted component missing
the remainder must have had an edge to Y from outside W. -/
theorem far (hc : C ∈ counted G (returned H P Y p) \ counted G H)
    (no : Disjoint C (W \ Y)) : C ∈ touched G (returned H P Y p) (links G (H \ W) Y) := by
  obtain ⟨new,old⟩ := mem_sdiff.mp hc
  obtain ⟨cs,t,closed⟩ := mem_counted.mp new
  have inc : C ⊆ H \ Y := by
    intro u hu
    exact (mem_union.mp (cs hu)).resolve_left fun h => disjoint_left.mp no
      (closed _ hu _ (d.remains p d.rest) (d.xp _ (mem_erase.mp h).2).symm) d.rest
  refine mem_touched.mpr ⟨new,?_⟩
  by_contra bad
  apply old
  refine mem_counted.mpr ⟨inc.trans sdiff_subset,t,?_⟩
  intro u hu v hv e
  by_cases tip : v ∈ Y
  · obtain ⟨uh,ny⟩ := mem_sdiff.mp (inc hu)
    have nw : u ∉ W := fun h => disjoint_left.mp no hu (mem_sdiff.mpr ⟨h,ny⟩)
    exact (bad ⟨(v,u),mem_links.mpr ⟨⟨tip,mem_sdiff.mpr ⟨uh,nw⟩⟩,e.symm⟩,hu⟩).elim
  exact closed _ hu _ (mem_union_right _ (mem_sdiff.mpr ⟨hv,tip⟩)) e

theorem return_count (p : V) :
    (counted G (returned H P Y p)).card + 23 <
      (counted G H).card + crossing G (H \ W) Y + 2 * crossing J W Y := by
  classical
  let S := returned H P Y p
  let U := counted G S \ counted G H
  let near := fun C : Finset V => ¬ Disjoint C (W \ Y)
  have inc : U ⊆ counted G S := sdiff_subset
  have close := d.near_budget (d.remains p)
    (show U.filter near ⊆ counted G S from (filter_subset _ _).trans inc)
    (fun _ h => (mem_filter.mp h).2)
  have outside : U.filter (fun C => ¬ near C) ⊆ touched G S (links G (H \ W) Y) :=
    fun _ hc => d.far (mem_filter.mp hc).1 (not_not.mp (mem_filter.mp hc).2)
  have extra := (card_le_card outside).trans (touched_le G S _)
  rw [links_card] at extra
  have parts := card_filter_add_card_filter_not (s := U) near
  have le : (counted G S).card ≤ (counted G H).card + U.card := by
    have eq := card_sdiff_add_card_inter (counted G S) (counted G H)
    have bound := card_le_card (inter_subset_right (s₁ := counted G S) (s₂ := counted G H))
    unfold U
    omega
  change (counted G S).card + 23 < _
  unfold crossing at *
  omega

/-- All witness edges survive in the ambient incidence sum, even when
the witness omits some edges on its support. -/
theorem charges :
    crossing G (H \ W) Y + crossing J W Y ≤ crossing G H Y ∧
    crossing G H Y + crossing G (B \ P) Y ≤ 15 := by
  unfold crossing
  rw [← sum_add_distrib,← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro y _
    have k := degIn_union (G := G) (show Disjoint (H \ W) W from sdiff_disjoint) y
    rw [sdiff_union_of_subset d.w.sub] at k
    rw [k]
    exact Nat.add_le_add_left (card_le_card (d.w.anchors_le y)) _
  have h := sum_le_sum (fun y hy => (d.degrees hy).2.2)
  rw [sum_const,smul_eq_mul,d.triple.size] at h
  exact h

theorem improves (hp : p ∈ P) :
    total G (returned H P Y p) (claw B P Y p) < total G H B := by
  have count := d.return_count p
  have edges := d.return_edges hp
  have claw := d.claw_cost hp
  obtain ⟨paid,cap⟩ := d.charges
  unfold total
  rw [(d.valid hp).2.empty,d.fill.empty,card_empty]
  unfold cost at *
  omega

theorem impossible : False := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by rw [d.four.card_eq];decide)
  exact (d.improves hp).not_ge (d.primary.optimal _ _ (d.valid hp).1)

end ThreeTips.Display

/-- H5. At a high in any actual 5-critical witness, the high and its
opposite four cannot have three independent common neighbours. -/
theorem Witness.no_three_tips (w : Witness G H J W) (h : Primary G H B)
    (fill : Filled H B) (m : Reverse.Minimum G) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (Y : Finset V) : ¬ Tips.Triple G (insert x (anchors G B x)) Y :=
  fun t => ThreeTips.Display.impossible (G := G) (J := J) (P := anchors G B x) (Y := Y)
    ⟨m,h,fill,w,hx,high,rfl,t⟩

theorem High.no_three_tips (high : High G H x) (h : Primary G H B) (fill : Filled H B)
    (m : Reverse.Minimum G) (Y : Finset V) :
    ¬ Tips.Triple G (insert x (anchors G B x)) Y := by
  obtain ⟨J,W,w,hx,_,hi⟩ := high
  exact w.no_three_tips h fill m hx hi Y

end BK9.V3.Partition
