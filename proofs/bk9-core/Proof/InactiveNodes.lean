import InactiveSystem

/-! The actual moving indices at all reachable states of the restriction. -/
namespace BK9.V3.Partition
open Finset Static HighLabels Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D I Q : Finset V}
  {P : Finset (Finset V)} {x y u v a b c : V}

namespace MovingSystem
variable (A : MovingSystem G) {s t : A.State} {i h : A.Node}


theorem use_at (i : A.Node) :
    ∃ (s : A.State) (J : SimpleGraph V) (_ : DecidableRel J.Adj) (W : Finset V) (x : V),
      Witness G (A.H s \ A.D) J W ∧ x ∈ movingHighs s.val.state J W ∧
      s.val.rows i.val = anchors G s.val.state.B x := by
  obtain ⟨s,x,⟨J,d,W,w,mv⟩,eq⟩ := i.property
  exact ⟨s,J,d,W,x,w,mv,eq⟩

theorem changing_ref (i : A.Node) : Changing G A.p A.D A.ref i.val := by
  obtain ⟨s,J,d,W,x,w,mv,eq⟩ := A.use_at i
  have j := A.at_state s
  obtain ⟨_,I,c,_,key⟩ := j.moving_origin A.min w mv
  rw [s.val.rows_inj (eq.trans key.symm)]
  exact c.reached j.stage j.back

theorem ref_four (i : A.Node) : FourIndex G A.ref i.val :=
  (A.changing_ref i).index A.min A.joint.base

theorem changing (s : A.State) (i : A.Node) : Changing G A.p A.D s.val i.val :=
  (A.changing_ref i).reached A.joint.base (A.at_state s).path

theorem four (s : A.State) (i : A.Node) : FourIndex G s.val i.val :=
  (A.changing s i).index A.min (A.at_state s).stage

theorem apart (ne : i ≠ h) : Disjoint (A.ref.rows i.val) (A.ref.rows h.val) :=
  (A.changing_ref i).separate A.min (A.ref_four h) (fun eq => ne (Subtype.ext eq))

theorem one_index (hi : x ∈ A.ref.rows i.val) (hh : x ∈ A.ref.rows h.val) : i = h :=
  by_contra fun ne => disjoint_left.mp (A.apart ne) hi hh

theorem row_eq (hx : A.moving s x) (hi : x ∈ A.ref.rows i.val) :
    s.val.rows i.val = anchors G s.val.state.B x := by
  obtain ⟨h,hh,eq⟩ := A.origin hx
  exact A.one_index hh hi ▸ eq

theorem actual (s : A.State) (i : A.Node) :
    actualRows G A.p A.D s.val i.val = actualRows G A.p A.D A.ref i.val :=
  A.joint.base.actualRows_eq (A.at_state s).path i.val |>.symm

theorem support_eq (s : A.State) (i : A.Node) :
    support G (s.val.rows i.val) = support G (A.ref.rows i.val) :=
  A.joint.base.support_eq A.min (A.ref_four i) (A.at_state s).path

theorem current (s : A.State) (i : A.Node) :
    s.val.rows i.val = actualRows G A.p A.D A.ref i.val ∩ s.val.state.B :=
  A.joint.base.index_rows A.min (A.ref_four i) (A.at_state s).path

theorem representative (mem : u ∈ actualRows G A.p A.D A.ref i.val) (own : u ∈ A.H s) :
    u ∉ A.D ∧ Off s.val.state.right u ∧ (¬ Large G u → OptionAt G A.p s.val.state u) := by
  obtain ⟨t,J,d,W,x,w,mv,eq⟩ := A.use_at i
  have off := (off_high_iff.mp (mem_movingHighs.mp mv)).2
  rw [← A.actual t i] at mem
  exact (A.at_state t).stage.representative A.min (A.four t i) eq off (A.between t s) mem own

theorem same_index (xi : x ∈ A.ref.rows i.val) (xh : x ∈ A.H s)
    (yh : y ∈ A.ref.rows h.val) (e : G.Adj x y) : i = h := by
  have old := A.ref_four i
  have mob : Histories.Mobile G A.p A.D A.ref x := ⟨s.val,(A.at_state s).path,xh⟩
  exact A.one_index (A.joint.base.mobile_full A.min old xi mob ((A.ref_four h).sub yh) e) yh

theorem completes (hu : u ∈ support G (A.ref.rows i.val)) (own : u ∈ A.H s) :
    Completes G (s.val.rows i.val) u := by
  rw [← A.support_eq s i] at hu
  exact hu.resolve_left fun hit =>
    disjoint_right.mp ((A.at_state s).stage.tied.stable A.min).primary.disj own ((A.four s i).sub hit)

end MovingSystem
end BK9.V3.Partition
