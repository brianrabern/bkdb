import Partition.JointRules
import ThreeTipsStarts

/-! # A353 v2 VIII §§1,4. Starter separation for the witness-group argument -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D : Finset V} {l k : Lift V} {x : V}

theorem Joint.starter (j : Joint G p D l k) (m : Reverse.Minimum G)
    (st : GroupStart G p k.state D x) : x ∈ l.state.B := by
  cases st with
  | single one y a =>
    obtain ⟨I,f,eq,_⟩ := a.index (l := k) m
    refine j.alternatives m a eq (singleton_subset_iff.mpr ((a.wide m).effect m).hit) ?_ ?_
    · intro t ht
      rw [mem_singleton.mp ht]
      exact ⟨_,a⟩
    have sub : actualRows G p D k I ⊆ insert x (k.rows I) := by
      intro z hz
      rcases f.support m hz with h | full
      · exact mem_insert_of_mem h
      rw [eq] at full
      exact mem_insert.mpr (.inl (one.2 z full))
    have out : x ∉ k.rows I := by rw [eq]; simp
    exact (card_le_card sub).trans (by
      rw [card_insert_of_notMem out,f.four.card_eq,card_singleton])
  | ordinary small a b diff first second =>
    obtain ⟨I,f,eq,_⟩ := first.index (l := k) m
    refine j.alternatives m first eq (T := {a,b})
      (insert_subset ((first.wide m).effect m).hit
        (singleton_subset_iff.mpr ((second.wide m).effect m).hit)) ?_ ?_
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact ⟨_,first⟩
      exact ⟨_,second⟩
    rw [card_pair diff]
    exact j.stage.actual_six m f (first.departure_row m eq) small
  | large _ size all =>
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (anchors G k.state.B x).card by omega)
    exact j.four_choices m (all _ hy) fun t h => ⟨_,all t h⟩

theorem GroupStart.index (st : GroupStart G p k.state D x) (m : Reverse.Minimum G) :
    ∃ I, Changing G p D k I ∧ k.rows I = anchors G k.state.B x ∧
      x ∈ actualRows G p D k I := by
  have act : ∃ y, Initiate G p D k.state x y (k.state.turn x y) := by
    cases st with
    | single _ _ a => exact ⟨_,a⟩
    | ordinary _ _ _ _ a _ => exact ⟨_,a⟩
    | large _ size all =>
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (anchors G k.state.B x).card by omega)
      exact ⟨_,all _ hy⟩
  obtain ⟨y,a⟩ := act
  obtain ⟨I,_,eq,c⟩ := a.index (l := k) m
  exact ⟨I,c,eq,a.departure_row m eq⟩

theorem Joint.start_separation (j : Joint G p D l k) (m : Reverse.Minimum G) :
    StartSeparation G p k.state D := by
  intro x y a b e
  obtain ⟨I,c,eq,xi⟩ := a.index (k := k) m
  obtain ⟨J,d,key,yj⟩ := b.index (k := k) m
  obtain ⟨_,eff⟩ := a.effect m
  by_cases h : I = J
  · exact eq.symm.trans (h.symm ▸ key)
  exact (j.separate m c (d.index m j.stage) h xi eff.own
    (j.starter m a) yj (j.starter m b) e).elim

end BK9.V3.Partition
