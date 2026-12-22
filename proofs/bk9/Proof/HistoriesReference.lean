import HistoriesPersistence

/-! VIII §2. Three contacts survive along a return walk. -/

namespace BK9.V3.Histories
open Finset GallaiForest Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] {D T W : Finset V} {p q r : Position V}
  {L K : Lift V} {x y v : V}

theorem three_step (m : Reverse.Minimum G) (g : Stage G p D L)
    (act : Initiate G p D L.state x y r) (sub : T ⊆ D)
    (now : v ∈ r.H \ T)
    (prior : v ∈ L.state.H \ T → 3 ≤ (cyclicRows G (L.state.H \ T) v).card) :
    3 ≤ (cyclicRows G (r.H \ T) v).card := by
  obtain ⟨eq,_,out,_⟩ := act.reduced m sub
  by_cases vy : v = y
  · subst v
    rw [entrant_cycles m g act sub]
    exact le_trans (by decide : 3 ≤ 5) (g.entry_degree m act sub).ge
  have old := mem_erase.mp ((mem_insert.mp (eq ▸ now : v ∈ insert y ((L.state.H \ T).erase x))).resolve_left vy)
  have lo := prior old.2
  let C := cyclicRows G (L.state.H \ T) v
  have keep : C.erase x ⊆ cyclicRows G (r.H \ T) v := by
    intro u hu
    obtain ⟨ne,mem⟩ := mem_erase.mp hu
    have edge := mem_cyclicRows.mp mem
    have here := residual_sub act m sub (mem_erase.mpr ⟨ne,(mem_anchors.mp edge.2.1).1⟩)
    exact mem_cyclicRows.mpr (survives m act sub edge now here)
  by_cases lost : x ∈ C
  case neg =>
    rw [erase_eq_of_notMem lost] at keep
    exact lo.trans (card_le_card keep)
  have adj := (mem_anchors.mp (mem_cyclicRows.mp lost).2.1).2.symm
  obtain ⟨M,W,w,hx,dec,rule⟩ := act.test
  rcases neighbour_rule rule m act.source w hx
      (mem_anchors.mpr ⟨(mem_sdiff.mp old.2).1,adj⟩) with inside|⟨full,_⟩
  · have big := w.enlarge sdiff_subset
    have cap := critical_cap big hx m (act.source.stable m).primary.flip
    have incl : W.erase x ⊆ r.H \ T :=
      (erase_subset_erase _ (w.sub.trans (sdiff_subset_sdiff (Subset.refl _) sub))).trans
        (residual_sub act m sub)
    apply le_trans _ (card_le_card (remainder_cycles big hx cap incl (mem_erase.mpr ⟨old.1,inside⟩)))
    have n := w.lower inside
    have xb := mem_anchors.mpr (show x ∈ W ∧ G.Adj v x from ⟨hx,adj.symm⟩)
    rw [card_erase_of_mem xb]
    unfold degIn at n
    omega
  have yn : y ∈ cyclicRows G (r.H \ T) v := by
    have ym : y ∈ r.H \ T := by rw [eq]; exact mem_insert_self _ _
    exact mem_cyclicRows.mpr (cyclic_step m g act sub now ym (full _ ((act.wide m).effect m).hit)
      (fun _ h => (out (mem_sdiff.mp h).1).elim))
  have fresh : y ∉ C.erase x :=
    fun h => out (mem_sdiff.mp (mem_anchors.mp (cyclic_sub (mem_erase.mp h).2)).1).1
  apply le_trans _ (card_le_card (insert_subset yn keep))
  rw [card_insert_of_notMem fresh,card_erase_add_one lost]
  exact lo

theorem three_path (m : Reverse.Minimum G) (g : Stage G p D L)
    (path : ReflTransGen (Transit G p D) L K) (sub : T ⊆ D)
    (lo : 3 ≤ (cyclicRows G (L.state.H \ T) v).card) (now : v ∈ K.state.H \ T) :
    3 ≤ (cyclicRows G (K.state.H \ T) v).card := by
  induction path with
  | refl => exact lo
  | tail path step ih =>
    obtain ⟨x,y,act,_⟩ := step
    exact three_step m (g.reached m path) act sub now ih

theorem reference_three (m : Reverse.Minimum G) (g : Stage G p D L)
    (path : ReflTransGen (Transit G p D) L K) (w : Witness G (K.state.H \ D) M W)
    (hv : v ∈ W) (old : v ∈ L.state.H) (sub : T ⊆ D) :
    3 ≤ (cyclicRows G (L.state.H \ T) v).card := by
  classical
  have reduced := w.enlarge (sdiff_subset_sdiff (Subset.refl _) sub)
  exact three_path m (g.reached m path) (g.terminal _ path) sub
    ((by decide : 3 ≤ 4).trans (witness_four reduced hv))
    (mem_sdiff.mpr ⟨old,fun h => (mem_sdiff.mp (w.sub hv)).2 (sub h)⟩)

theorem reference_both (m : Reverse.Minimum G) (g : Stage G p D L)
    (path : ReflTransGen (Transit G p D) L K) (w : Witness G (K.state.H \ D) M W)
    (hv : v ∈ W) (old : v ∈ L.state.H) :
    3 ≤ (cyclicRows G L.state.H v).card ∧ 3 ≤ (cyclicRows G (L.state.H \ D) v).card :=
  ⟨by simpa using reference_three m g path w hv old (empty_subset D),
    reference_three m g path w hv old (Subset.refl _)⟩

end BK9.V3.Histories
