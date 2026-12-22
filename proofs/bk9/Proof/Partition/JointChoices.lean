import Partition.MobileIndex

/-! # A353 v2 VIII §1. Four, two or one entrant according to the node -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p r : Position V} {D I : Finset V} {l k : Lift V} {x y : V}

theorem Stage.actual_eight (g : Stage G p D k) (m : Reverse.Minimum G) (f : FourIndex G k I) :
    (actualRows G p D k I).card ≤ 8 := by
  by_contra! many
  obtain ⟨K,sub,size⟩ := exists_subset_card_eq (show 9 ≤ _ from many)
  exact m.cliqueFree K ⟨fun _ i _ j => g.clique m f (sub i) (sub j),size⟩

theorem Stage.actual_six (g : Stage G p D k) (m : Reverse.Minimum G) (f : FourIndex G k I)
    (mem : x ∈ actualRows G p D k I) (small : ¬ Large G x) :
    (actualRows G p D k I).card ≤ 6 := by
  by_contra! many
  obtain ⟨K,hit,sub,size⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr mem) (show ({x} : Finset V).card ≤ 7 by simp) many
  exact small ⟨K,⟨fun _ i _ j => g.clique m f (sub i) (sub j),size⟩,singleton_subset_iff.mp hit⟩

theorem Joint.four_choices (j : Joint G p D l k) (m : Reverse.Minimum G)
    (a : Initiate G p D k.state x y r)
    (act : ∀ t ∈ anchors G k.state.B x, ∃ s, Initiate G p D k.state x t s) :
    x ∈ l.state.B := by
  obtain ⟨I,f,eq,_⟩ := a.index (l := k) m
  apply j.alternatives m a eq (Subset.refl _) act
  rw [((a.wide m).four m).card_eq]
  exact j.stage.actual_eight m f

theorem Joint.two_choices (j : Joint G p D l k) (m : Reverse.Minimum G)
    (a : Initiate G p D k.state x y r) (small : ¬ Large G x)
    (many : 2 ≤ (anchors G k.state.B x ∩ options G p k.state).card)
    (act : ∀ t ∈ anchors G k.state.B x, OptionAt G p k.state t →
      ∃ s, Initiate G p D k.state x t s) : x ∈ l.state.B := by
  obtain ⟨I,f,eq,_⟩ := a.index (l := k) m
  refine j.alternatives m a eq (T := anchors G k.state.B x ∩ options G p k.state)
    inter_subset_left (fun t h => act t (mem_inter.mp h).1 (mem_options.mp (mem_inter.mp h).2)) ?_
  exact (j.stage.actual_six m f (a.departure_row m eq) small).trans (by omega)

theorem Joint.protected_choice (j : Joint G p D l k) (m : Reverse.Minimum G)
    (a : Initiate G p D k.state x y r) (on : ¬ Off k.state.right x) : x ∈ l.state.B := by
  obtain ⟨I,f,eq,_⟩ := a.index (l := k) m
  obtain ⟨i,A,K,b⟩ := (a.wide m).bond m eq on
  have sub : actualRows G p D k I ⊆ A := fun _ mem => b.left.le (f.support m mem)
  refine j.alternatives m a eq (singleton_subset_iff.mpr ((a.wide m).effect m).hit) ?_ ?_
  · intro t ht
    rw [mem_singleton.mp ht]
    exact ⟨r,a⟩
  rw [card_singleton]
  exact (card_le_card sub).trans b.five.card_eq.le

end BK9.V3.Partition
