import FullNine

/-! # One additional linked contact at a witness row, XV §§5–6 -/

namespace BK9.V3.Partition
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] {H S B U : Finset V} {x y z : V}

/-- An additional contact which links back to the remaining witness. -/
def WitnessExtraContact (G : SimpleGraph V) (H : Finset V) (J : SimpleGraph V) [DecidableRel J.Adj]
    (S : Finset V) (x y : V) : Prop :=
  y ∈ H ∧ G.Adj x y ∧ y ∉ anchors J S x ∧
    (y ∈ S ∨ ∃ v ∈ S.erase x, G.Adj y v)

namespace Witness
variable (w : Witness G H J S) (mn : Primary G H B)
    (bound : G.degree x ≤ 9) (hx : x ∈ S)
include w mn bound hx

theorem linked_budget (sub : U ⊆ H) (hit : ∀ u ∈ U, G.Adj x u)
    (back : ∀ u ∈ U, u ∈ S ∨ ∃ v ∈ S.erase x, G.Adj u v) :
    cost G (H.erase x) + U.card ≤ cost G H := by
  have inc : U ⊆ H.erase x := fun _ hu => mem_erase.mpr ⟨(hit _ hu).ne.symm,sub hu⟩
  have far (C : Finset V) (count : C ∈ counted G (H.erase x)) : Disjoint C U := by
    apply Finset.disjoint_left.mpr
    intro u uc up
    have sep := w.remainder mn bound hx count
    rcases back u up with us | ⟨v,vs,e⟩
    · exact Finset.disjoint_left.mp sep uc (mem_erase.mpr ⟨(hit _ up).ne.symm,us⟩)
    have vc := (mem_counted.mp count).2.2 u uc v (erase_subset_erase _ w.sub vs) e
    exact Finset.disjoint_left.mp sep vc vs
  have gain := uncounted_gain (notMem_erase x H) inc far
  have eq : anchors G U x = U := Subset.antisymm (filter_subset _ _)
    (fun _ hu => mem_anchors.mpr ⟨hu,hit _ hu⟩)
  unfold degIn at gain
  rw [insert_erase (w.sub hx),eq] at gain
  exact gain

theorem spare (extra : WitnessExtraContact G H J S x y) :
    cost G H = cost G (H.erase x) + 5 ∧ anchors G H x = insert y (anchors J S x) := by
  obtain ⟨yh,e,no,back⟩ := extra
  have sub : insert y (anchors J S x) ⊆ H := insert_subset yh ((filter_subset (J.Adj x) S).trans w.sub)
  have hit : ∀ u ∈ insert y (anchors J S x), G.Adj x u := by
    intro u hu
    rcases mem_insert.mp hu with rfl | h
    · exact e
    · exact w.edges (mem_anchors.mp h).2
  have gain := w.linked_budget mn bound hx sub hit (by
    intro u hu
    rcases mem_insert.mp hu with rfl | h
    · exact back
    · exact .inl (mem_anchors.mp h).1)
  have low : 4 ≤ (anchors J S x).card := w.critical.min_degree hx
  rw [card_insert_of_notMem no] at gain
  have eq : cost G H = cost G (H.erase x) + 5 := le_antisymm (mn.saving (w.sub hx)) (by omega)
  refine ⟨eq,?_⟩
  symm
  apply eq_of_subset_of_card_le (fun _ h => mem_anchors.mpr ⟨sub h,hit _ h⟩)
  rw [card_insert_of_notMem no]
  exact (mn.opposite bound (w.sub hx) eq).1.le.trans (by omega)

theorem only_spare (ey : WitnessExtraContact G H J S x y) (ez : WitnessExtraContact G H J S x z) : z = y := by
  have hit := (mem_anchors.mpr ⟨ez.1,ez.2.1⟩ : z ∈ anchors G H x)
  rw [(w.spare mn bound hx ey).2] at hit
  exact (mem_insert.mp hit).resolve_right ez.2.2.1

end Witness
end BK9.V3.Partition
