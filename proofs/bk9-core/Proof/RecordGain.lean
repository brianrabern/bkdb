import FourSurplus
import TerminalContact
import Partition.Protected

/-! # XIII §1. Three rows of a recorded four cannot simultaneously gain five -/
namespace BK9.V3.Partition
open Finset SimpleGraph BK9.V3.Slots
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H B R T : Finset V} {a : V}

theorem Recorded.no_three_gain (r : Recorded G H R a) (m : Reverse.Minimum G)
    (h : Primary G H B) (fill : Filled H B) (sub : T ⊆ R) (size : T.card = 3)
    (gain : ∀ u ∈ T, GainFive G H u) : False := by
  have ab := (fill a).resolve_left fun ah =>
    h.left _ (insert_subset ah r.sub) (r.four.insert r.record)
  obtain ⟨u,ut⟩ := card_pos.mp (show 0 < T.card by omega)
  let P := anchors G B u
  have p : G.IsNClique 4 P := (h.opposite (m.degree_le _) (r.sub (sub ut)) (gain u ut)).2.1
  have ap : a ∈ P := mem_anchors.mpr ⟨ab,(r.record _ (sub ut)).symm⟩
  have pb : P ⊆ B := filter_subset _ _
  have cross {v z} (vt : v ∈ T) (zp : z ∈ P) : G.Adj v z := by
    have eq := h.opp_coincide m.degree_le (r.sub (sub vt)) (gain v vt) pb p ap
      (r.record _ (sub vt)).symm
    rw [eq] at zp
    exact (mem_anchors.mp zp).2
  apply r.nonlarge m (sub ut)
  refine ⟨T ∪ P,⟨?_,?_⟩,mem_union_left _ ut⟩
  · intro i hi j hj ne
    rcases mem_union.mp hi with it | ip <;> rcases mem_union.mp hj with jt | jp
    · exact r.four.isClique (sub it) (sub jt) ne
    · exact cross it jp
    · exact (cross jt ip).symm
    exact p.isClique ip jp ne
  rw [card_union_of_disjoint (h.disj.mono (sub.trans r.sub) pb),size,p.card_eq]

end BK9.V3.Partition
