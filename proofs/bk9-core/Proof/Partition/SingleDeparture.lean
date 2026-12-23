import Partition.Depart

/-! # A353 v2 VI §2. Form of the first departure of a regular occupant -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x : V} {p q r : Position V}

theorem OptionalMove.keeps_left (step : OptionalMove G p q) (m : Reverse.Minimum G)
    (g : Stable G p) (a : Regular G p i x) (own : x ∈ p.B) : x ∈ q.B := by
  rcases step with ex | extra | shrink
  · exact ex.keeps_left m g a own
  · cases extra with
    | compare _ _ _ _ _ left _ =>
      obtain ⟨Q,z,lab,hit⟩ := a.on_label m g own
      exact left _ _ _ lab hit
    | _ => exact own
  cases shrink with
  | register => exact own
  | change c _ ha hb _ _ => exact (g.no_shrink m c ⟨ha,hb⟩).elim

theorem OptionalMove.keeps_right (step : OptionalMove G p q) (m : Reverse.Minimum G)
    (g : Stable G p) (a : Regular G p.flip i x) (own : x ∈ p.H) : x ∈ q.H := by
  rcases step with ex | extra | shrink
  · exact ex.keeps_right m g a own
  · cases extra with
    | compare _ _ _ _ _ _ right =>
      obtain ⟨Q,z,lab,hit⟩ := a.on_label m g.flip own
      exact right _ _ _ lab hit
    | _ => exact own
  cases shrink with
  | register => exact own
  | change c _ ha hb _ _ => exact (g.no_shrink m c ⟨ha,hb⟩).elim

theorem Local.depart_left (step : Local G p q) (g : Good G p)
    (own : x ∈ p.B) (small : ¬ Large G x) (gone : x ∉ q.B) :
    x ∉ q.H ∧ p.B.erase x ⊆ q.B := by
  have off := disjoint_left.mp g.primary.disj own
  cases step with
  | fill => exact (gone (mem_insert_of_mem own)).elim
  | release y u =>
    have eq : x = u := by
      by_contra diff
      exact gone (mem_erase.mpr ⟨diff,mem_insert_of_mem own⟩)
    subst u
    exact ⟨off,erase_subset_erase _ (subset_insert _ _)⟩
  | deletion u =>
    have eq : x = u := by
      by_contra diff
      exact gone (mem_erase.mpr ⟨diff,own⟩)
    subst u
    exact ⟨off,Subset.refl _⟩
  | large u v _ big =>
    have ne : x ≠ u := fun e => small (e.symm ▸ big)
    exact (gone (mem_insert_of_mem (mem_erase.mpr ⟨ne,own⟩))).elim

theorem Local.keep_right (step : Local G p q) (m : Reverse.Minimum G) (g : Good G p)
    (own : x ∈ p.H) (small : ¬ Large G x) : x ∈ q.H := by
  cases step with
  | large u v old big eq hit =>
    have lv := (g.primary.large_swap m old big eq hit).2.2.2.2
    exact mem_erase.mpr ⟨fun e => small (e.symm ▸ lv),mem_insert_of_mem own⟩
  | _ => exact own

theorem Regular.depart (a : Regular G p i x) (m : Reverse.Minimum G)
    (g : Stable G p) (step : Move G p q) (own : x ∈ p.B) (gone : x ∉ q.B) :
    Hole q.B q.H x ∧ p.B.erase x ⊆ q.B := by
  have small := actual_small m g.toReady a.mem
  rcases step with ⟨r,act,left,right,_⟩ | first | other
  · rw [← left] at gone
    rw [← left,← right]
    rcases act with loc | loc
    · obtain ⟨off,inc⟩ := loc.depart_left g.toGood own small gone
      exact ⟨⟨gone,off⟩,inc⟩
    exact (gone (loc.keep_right m g.flip.toGood own small)).elim
  · exact (gone (first.keeps_left m g a own)).elim
  exact (gone (other.keeps_right m g.flip (by simpa using a) own)).elim

end BK9.V3.Partition
