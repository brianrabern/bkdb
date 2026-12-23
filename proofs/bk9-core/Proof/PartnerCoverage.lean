import JointModel
import MissingIndex

/-! # XIII §2. Each common row belongs to a site of the three tips -/
namespace BK9.V3.Partition.MovingSystem
open Finset SimpleGraph Slots
variable {V : Type} [DecidableEq V] [Fintype V] {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    (A : MovingSystem G) {s t : A.State} {X Y Z : A.Node}
    {S T W : Finset V} {P Q : Finset (Finset V)} {x y z u a : V}

omit [DecidableRel J.Adj] [DecidableRel I.Adj] in
theorem missing_stays (old : a ∈ A.ref.state.H) (hit : a ∈ s.val.rows Z.val) (t : A.State) :
    a ∈ t.val.rows Z.val := by
  have ab := (A.four s Z).sub hit
  have now : a ∈ t.val.state.B := by
    apply ((A.at_state t).stage.tied.filled a).resolve_right
    intro ah
    have ref := disjoint_right.mp (A.joint.base.tied.stable A.min).primary.disj old
    have keep : a ∈ A.H t \ A.ref.state.B := mem_sdiff.mpr ⟨ah,ref⟩
    rw [A.fixed t,← A.fixed s] at keep
    exact disjoint_left.mp ((A.at_state s).stage.tied.stable A.min).primary.disj
      ab (mem_sdiff.mp keep).1
  rw [A.current] at hit ⊢
  exact mem_inter.mpr ⟨(mem_inter.mp hit).1,now⟩

variable (d : MovingTerminal A.family s J S P T x y X Y)
    (e : MovingTerminal A.family t I W Q T x z X Z)
    (yz : y ≠ z) (diff : Y ≠ Z) (ut : u ∈ T)
include d e yz diff ut

theorem covered_row : u ∈ A.carrier X ∨ u ∈ A.carrier Y ∨ u ∈ A.carrier Z := by
  by_contra! out
  obtain ⟨ux,uy,uz⟩ := out
  have ex := A.row_external d ut ux
  have ey := A.row_external d.swap ut uy
  have ex' := A.row_external e ut ux
  have ez := A.row_external e.swap ut uz
  have zp := (A.high_iff.mp e.swap.high).2
  have yp := (A.high_iff.mp d.swap.high).2
  have os := A.row_off d ut s
  have ot := A.row_off d ut t
  have us := (mem_filter.mp (d.triangle.low ut)).1
  have uw := (mem_filter.mp (e.triangle.low ut)).1
  have first := A.absent_candidate d.occurs us os ex ey d.triangle.ne zp ez.edge uz
  obtain ⟨zb,a,h⟩ := first e.triangle.ne yz
  have second := A.absent_candidate e.occurs uw ot ex' ez e.triangle.ne yp ey.edge uy
  have yb := (second d.triangle.ne yz.symm).1
  obtain ⟨K,c,ak,miss⟩ := h.node
  have same := A.missing_index d.occurs us os ex ey d.triangle.ne zp ez.edge uz zb
    h.old h.edge c ak miss
  subst K
  have no : ¬ Completes G (t.val.rows Z.val) u := fun full =>
    uz ((A.carrier_iff (e.fixed ut t)).mpr ⟨full,ot⟩)
  have again := A.missing_index e.occurs uw ot ex' ez e.triangle.ne yp ey.edge uy yb
    h.old h.edge (A.changing t Z) (A.missing_stays h.old ak t) no
  exact diff (Subtype.ext again.symm)

end BK9.V3.Partition.MovingSystem
