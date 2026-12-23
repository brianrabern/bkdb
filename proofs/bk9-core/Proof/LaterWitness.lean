import JointModel
import InactiveEndPlacement
import Partition.LaterContact

/-! # XV §§5–6. The actual comparison inputs at every reached state -/
namespace BK9.V3.Partition.MovingSystem
open Finset SimpleGraph Slots
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (A : MovingSystem G) {u : V}

theorem evidence_off (e : OffLabelEvidence A.family u) (t : A.State) :
    Off t.val.state.right u := by
  cases e with
  | @terminal s J S P T x y X Y _ occ d ut xn yn =>
    exact A.row_off ⟨occ,d,xn,yn⟩ ut t
  | @three s J S P a b c i j k _ occ low ab ac bc ao bo co ua ub uc =>
    rw [A.right t,← A.right s]
    have w := (A.local_inputs occ).witness
    let g := A.model
    have edge {v n} (vo : v ∈ A.restriction.family.occupied s n) (uv : J.Adj u v) :
        Off s.val.state.right v ∧ v ∈ A.restriction.H s ∧ G.Adj u v :=
      ⟨g.candidate_off n s v (A.restriction.family.within s n vo),(mem_inter.mp vo).2,w.edges uv⟩
    have each {v n} (vo : v ∈ A.restriction.family.occupied s n) (uv : J.Adj u v) :
        v ∈ Histories.cyclicRows G (A.H s) u ∧ Off s.val.state.right v := by
      obtain ⟨off,now,adj⟩ := edge vo uv
      exact ⟨(mem_sdiff.mp (Histories.new_cyclic A.min A.joint.base (A.at_state s).path
        (w.sub (mem_filter.mp low).1) (g.old n (A.restriction.family.within s n vo)) now adj)).1,off⟩
    apply A.three_off occ (mem_filter.mp low).1 (card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩)
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl)
    · exact each ao ua
    · exact each bo ub
    exact each co uc

theorem later_comparisons : LaterComparisons A.family where
  toEndPlacement := A.end_placement
  member := by
    intro s i u w wo _ ui fixed
    rw [A.carrier_eq] at ui
    rw [A.occupied_eq] at wo
    exact A.later_member (mem_inter.mp wo).1 ui (fun k => by rw [← A.family_pool]; exact fixed k)
  opposite_at := by
    intro s i u b own _ gain bi out adj e
    rw [A.family_pool] at bi
    rw [A.carrier_eq]
    exact A.later_opposite own (A.evidence_off e s) gain bi out adj
  label_gain := by
    intro s t J S P R U occ label sub size _ gain
    exact A.model.label_gain A.min occ label sub size gain

end BK9.V3.Partition.MovingSystem
