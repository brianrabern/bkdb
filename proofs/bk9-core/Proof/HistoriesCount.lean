import HistoriesMissing

/-! VIII §2. Discount completed changing indices. At each such index the
two differences of its four-sets have equal cardinality. The new cyclic
contacts which pay for the old ones are disjoint from the specified new
external contacts, even if v moved in the intervening walk. -/

namespace BK9.V3.Histories
open Finset Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] {D I J W N : Finset V} {p : Position V}
  {L K : Lift V} {u v y : V}

theorem external_balance (m : Reverse.Minimum G) (g : BK9.V3.Partition.Stage G p D L)
    (path : ReflTransGen (Transit G p D) L K) (old : v ∈ L.state.H) (vh : v ∈ K.state.H)
    (ext : ∀ u ∈ N, External G p D L K v u) :
    ∃ Y : Finset V, (cyclicRows G L.state.H v).card + N.card ≤ (cyclicRows G K.state.H v).card + Y.card ∧
      ∀ y ∈ Y, Missing G p D L K v y := by
  classical
  let A := cyclicRows G L.state.H v
  let B := cyclicRows G K.state.H v
  let Y := (A \ B).filter (Missing G p D L K v)
  let F := (univ : Finset (Finset V)).filter fun I =>
    Changing G p D K I ∧ Completes G (K.rows I) v
  let pay := fun I => L.rows I \ K.rows I
  let cost := fun I => K.rows I \ L.rows I
  have t := g.reached m path
  have atF {I} (h : I ∈ F) : Changing G p D K I ∧ Completes G (K.rows I) v :=
    (mem_filter.mp h).2
  have offered {I} (_h : I ∈ F) : pay I ⊆ actualRows G p D K I :=
    sdiff_subset.trans (actualRows_in (g.terminal _ path) I)
  have dis : (F : Set (Finset V)).PairwiseDisjoint pay := by
    intro I hi J hj ne
    exact ((atF hi).1.actual_apart m t ((atF hj).1.index m t) ne).mono (offered hi) (offered hj)
  have ndis : Disjoint N (F.biUnion pay) := by
    apply disjoint_left.mpr
    intro x xn xf
    obtain ⟨I,hi,mem⟩ := mem_biUnion.mp xf
    obtain ⟨J,c,row,no⟩ := (ext x xn).node
    have ne : I ≠ J := fun eq => no (eq ▸ (atF hi).2)
    exact disjoint_left.mp ((atF hi).1.actual_apart m t (c.index m t) ne)
      (offered hi mem) row
  have new : N ∪ F.biUnion pay ⊆ B \ A := by
    intro x hx
    rcases mem_union.mp hx with hn|hf
    · have e := ext _ hn
      exact new_cyclic m g path vh e.old e.now e.edge
    obtain ⟨I,hi,row⟩ := mem_biUnion.mp hf
    exact completed_shift m g path old vh (atF hi).1 (atF hi).2 row
  have lost : A \ B ⊆ Y ∪ F.biUnion cost := by
    intro x hx
    obtain ⟨xb,I,c,mem⟩ := lost_index m g path vh hx
    have hxA := (mem_sdiff.mp hx).1
    have xh := (mem_anchors.mp (cyclic_sub hxA)).1
    by_cases full : Completes G (K.rows I) v
    · have ref := ((c.index m t).walk m (g.terminal _ path)).1
      have out : x ∉ L.rows I := fun h =>
        disjoint_right.mp (g.tied.stable m).primary.disj xh (ref.sub h)
      exact mem_union_right _ (mem_biUnion.mpr ⟨I,mem_filter.mpr ⟨mem_univ _,c,full⟩,
        mem_sdiff.mpr ⟨mem,out⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,xh,xb,mem_cyclicRows.mp hxA,I,c,mem,full⟩)
  have exchange : (F.biUnion cost).card ≤ (F.biUnion pay).card := by
    rw [card_biUnion dis]
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro I hi
    have f := (atF hi).1.index m t
    have ref := (f.walk m (g.terminal _ path)).1
    exact (card_sdiff_comm (f.four.card_eq.trans ref.four.card_eq.symm)).le
  have incoming := card_le_card new
  rw [card_union_of_disjoint ndis] at incoming
  have outgoing := (card_le_card lost).trans (card_union_le _ _)
  have first := card_sdiff_add_card_inter A B
  have second := card_sdiff_add_card_inter B A
  rw [inter_comm B] at second
  refine ⟨Y,?_,fun _ h => (mem_filter.mp h).2⟩
  change A.card + N.card ≤ B.card + Y.card
  omega

theorem missing_count (m : Reverse.Minimum G) (g : BK9.V3.Partition.Stage G p D L)
    (path : ReflTransGen (Transit G p D) L K) (w : Witness G (K.state.H \ D) M W)
    (hv : v ∈ W) (pos : N.Nonempty) (ext : ∀ u ∈ N, External G p D L K v u) :
    v ∈ L.state.H ∧ N ⊆ cyclicRows G K.state.H v ∧
    4 ≤ (cyclicRows G K.state.H v).card ∧ (cyclicRows G K.state.H v).card ≤ 5 ∧
    ∃ Y : Finset V, 3 + N.card ≤ (cyclicRows G K.state.H v).card + Y.card ∧
      ∀ y ∈ Y, Missing G p D L K v y := by
  obtain ⟨u,hu⟩ := pos
  have vh := (mem_sdiff.mp (w.sub hv)).1
  have old := (ext _ hu).origin m g path vh
  obtain ⟨lo,hi⟩ := cyclic_bounds m ((g.reached m path).tied.stable m).primary.flip
    (w.enlarge sdiff_subset) hv
  have h := (reference_both m g path w hv old).1
  obtain ⟨Y,le,all⟩ := external_balance m g path old vh ext
  refine ⟨old,?_,lo,hi,Y,(Nat.add_le_add_right h _).trans le,all⟩
  intro i hi
  have e := ext i hi
  exact (mem_sdiff.mp (new_cyclic m g path vh e.old e.now e.edge)).1

theorem joint_count (m : Reverse.Minimum G) (j : Joint G p D L K)
    (w : Witness G (K.state.H \ D) M W) (hv : v ∈ W)
    (pos : N.Nonempty) (ext : ∀ u ∈ N, External G p D L K v u) :
    v ∈ L.state.H ∧ N ⊆ cyclicRows G K.state.H v ∧
    4 ≤ (cyclicRows G K.state.H v).card ∧ (cyclicRows G K.state.H v).card ≤ 5 ∧
    ∃ Y : Finset V, 3 + N.card ≤ (cyclicRows G K.state.H v).card + Y.card ∧
      ∀ y ∈ Y, Missing G p D L K v y :=
  missing_count m j.base j.path w hv pos ext

end BK9.V3.Histories
