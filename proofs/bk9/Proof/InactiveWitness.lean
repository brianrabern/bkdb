import InactiveStarts

/-! The two reductions at the joint maximum use the same original witness.
The protected reduction already supplies valid triangle records for type U. -/
namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}


variable {l k : Lift V}

namespace Joint
variable (j : Joint G p D l k) (m : Reverse.Minimum G) (w : Witness G (k.state.H \ D) J W)
include j m w

/-- The static input constructed from the witness of H minus D, before XI. -/
theorem reduced_static (no : NoExternalTriple G J k.state W) (n : ¬FiveOreOn J W) :
    let U := typeURows G J k.state W
    let P := activeGroups G J k.state.B W U
    ∃ T Y X, ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj),
      Inactive.Final J W P U T Y K X ∧ Static K X (Inactive.retained P K X) := by
  obtain ⟨T,d,th⟩ := w.inactive_inputs m j.stage.tied j.stage.declared
    (j.starter_separation m) ((j.receipts_iff m w).mpr no)
  exact ⟨T,d.static_of_nonOre th n⟩

/-- The opposite four is an exact index for the moving-high cliques, even
before using Ore descent to bound their orders. -/
theorem moving_adj (hx : x ∈ movingHighs k.state J W) (hy : y ∈ movingHighs k.state J W)
    (diff : x ≠ y) :
    J.Adj x y ↔ anchors G k.state.B x = anchors G k.state.B y := by
  obtain ⟨a,ox⟩ := off_high_iff.mp (mem_movingHighs.mp hx)
  obtain ⟨b,oy⟩ := off_high_iff.mp (mem_movingHighs.mp hy)
  refine ⟨w.off_of_starts m j.stage.tied j.stage.declared (j.starter_separation m)
    x (mem_filter.mpr a) y (mem_filter.mpr b) ox oy,?_⟩
  intro eq
  apply ((w.enlarge sdiff_subset).completion_group m j.stage.tied a.1 a.2.ge).2.2 _ _ diff
  rw [highGroup,eq]
  exact mem_highGroup ..

/-- Any protected reduction can itself supply the family of triangles for
type U. No receipt estimate is needed here. -/
theorem protected_records {K : SimpleGraph V} [DecidableRel K.Adj]
    {mate : V → V} (r : ProtectedReduction J W (protectedFours k.state J W) T mate K R) :
    WitnessGroups G J p k.state D W (typeURows G J k.state W) T := by
  refine ⟨m,j.stage.tied,j.stage.declared,w,fun _ h => (mem_typeURows.mp h).1,?_,?_⟩
  · intro x hx
    obtain ⟨hi,i,Q,z,u,h,xq,_⟩ := mem_typeURows.mp hx
    have pr := protected_iff.mpr (show HighAt J W x ∧ ¬ Off k.state.right x from
      ⟨mem_filter.mp hi,fun off => off _ _ _ h xq⟩)
    exact ⟨fun a => disjoint_left.mp StaticCore.high_low hi ((r.family.terminal x pr).low a),
      (mem_protectedFours.mp (r.label x pr).1).1⟩
  intro x hx
  obtain ⟨_,_,_,_,_,_,_,only,_⟩ := (mem_typeURows.mp hx).2
  exact only

theorem protected_family (ore : FiveOreOn J W) :
    let U := typeURows G J k.state W
    let P := protectedFours k.state J W
    ∃ (tri : V → Finset V) (mate : V → V) (K : SimpleGraph V)
      (_ : DecidableRel K.Adj) (R : Finset V),
      ProtectedReduction J W P tri mate K R ∧
      WitnessGroups G J p k.state D W U tri ∧ U ⊆ protectedSet J W P ∧
      (∀ x ∈ U, mate x ∈ movingHighs k.state J W ∧ mate x ∈ Inactive.active J W U) ∧
      W.card = R.card + 4 * P.card := by
  obtain ⟨tri,mate,K,dec,R,r⟩ := (j.low_splits_of_ore m w ore).all_protected
  have s := j.protected_records m w r
  refine ⟨tri,mate,K,dec,R,r,s,s.inactive_protected,?_,r.size_labels⟩
  intro x hx
  have mov := (r.label x (s.inactive_protected hx)).2
  exact ⟨mem_movingHighs.mpr mov,s.off_active mov⟩

end Joint
end BK9.V3.Partition
