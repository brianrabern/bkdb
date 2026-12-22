import InactiveMaximum
import ThreeTipsJoint

/-! XIII §1 / XV §1. One fixed joint reference and maximum give a finite
state space. Include every reduced-side witness at each reached state. -/
namespace BK9.V3.Partition
open Finset Static HighLabels Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [dJ : DecidableRel J.Adj] {W D I Q : Finset V}
  {P : Finset (Finset V)} {x y u v a b c : V}

structure MovingSystem (G : SimpleGraph V) [DecidableRel G.Adj] where
  min : Reverse.Minimum G
  p : Position V
  D : Finset V
  ref : Lift V
  root : Lift V
  joint : Joint G p D ref root

namespace MovingSystem

theorem exists_of_minimum (m : Reverse.Minimum G) : Nonempty (MovingSystem G) := by
  obtain ⟨p,D,l,k,j⟩ := joint_exists m
  exact ⟨m,p,D,l,k,j⟩

variable (A : MovingSystem G)

abbrev State := {k : Lift V // ReflTransGen (MovingTurn G A.p A.D A.ref) A.root k}

def start : A.State := ⟨A.root,.refl⟩

noncomputable instance instState : Fintype A.State := Fintype.ofFinite _

abbrev H (s : A.State) := s.val.state.H

def moving (s : A.State) (x : V) : Prop :=
  ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj) (W : Finset V),
    Witness G (A.H s \ A.D) J W ∧ x ∈ movingHighs s.val.state J W

abbrev Node := {I : Finset V // ∃ (s : A.State) (x : V), A.moving s x ∧
  s.val.rows I = anchors G s.val.state.B x}

noncomputable instance instNode : Fintype A.Node := Fintype.ofFinite _

/-- H contains the declared rows. The occurrence predicate always uses
the witness on H minus D. P records exactly the labels with a high there. -/
def occurs (s : A.State) (J : SimpleGraph V) (W : Finset V) (P : Finset (Finset V)) : Prop :=
  Witness G (A.H s \ A.D) J W ∧ ∃ _ : DecidableRel J.Adj, P = protectedFours s.val.state J W

theorem at_state (s : A.State) : Joint G A.p A.D A.ref s.val :=
  (A.joint.moving_walk A.min s.property).1

theorem right (s : A.State) : s.val.state.right = A.root.state.right :=
  (A.joint.moving_walk A.min s.property).2.1

theorem fixed (s : A.State) : A.H s \ A.ref.state.B = A.H A.start \ A.ref.state.B :=
  (A.joint.moving_walk A.min s.property).2.2

theorem between (s t : A.State) : ReflTransGen (Transit G A.p A.D) s.val t.val :=
  (A.at_state s).back.trans (A.at_state t).path

variable {s t : A.State} {i : A.Node}

theorem occurs_iff :
    A.occurs s J W P ↔ Witness G (A.H s \ A.D) J W ∧ P = protectedFours s.val.state J W := by
  constructor
  · rintro ⟨w,d,eq⟩
    have h := Subsingleton.elim d dJ
    subst d
    exact ⟨w,eq⟩
  exact fun h => ⟨h.1,_,h.2⟩

omit [dJ : DecidableRel J.Adj] in
theorem witness (o : A.occurs s J W P) : Witness G (A.H s \ A.D) J W := o.1

theorem labels (o : A.occurs s J W P) : HighLabels J W P := by
  rw [(A.occurs_iff.mp o).2]
  exact (A.at_state s).witness_labels A.min o.1

theorem original_book (o : A.occurs s J W P) : P = protectedFours A.root.state J W :=
  (A.occurs_iff.mp o).2.trans (protectedFours_congr (A.right s))

theorem present_supported (s : A.State) :
    ∃ (J : SimpleGraph V) (W : Finset V) (P : Finset (Finset V)),
      A.occurs s J W P ∧ ∀ ⦃u v⦄, J.Adj u v → u ∈ W ∧ v ∈ W := by
  obtain ⟨J,d,W,w,edges,_⟩ := A.joint.restricted_witness A.min s.property
  exact ⟨J,W,_,⟨w,d,rfl⟩,edges⟩

theorem source (hx : A.moving s x) :
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj) (W : Finset V) (P : Finset (Finset V)),
      A.occurs s J W P ∧ OffHigh J W P x := by
  obtain ⟨J,d,W,w,mv⟩ := hx
  exact ⟨J,d,W,_,⟨w,d,rfl⟩,mem_movingHighs.mp mv⟩

theorem of_high (o : A.occurs s J W P) (h : OffHigh J W P x) : A.moving s x := by
  rw [(A.occurs_iff.mp o).2] at h
  exact ⟨J,_,W,o.1,mem_movingHighs.mpr h⟩

theorem moving_mem (hx : A.moving s x) : x ∈ A.H s \ A.D := by
  obtain ⟨J,d,W,w,mv⟩ := hx
  exact w.sub (mem_movingHighs.mp mv).1.1

theorem origin (hx : A.moving s x) : ∃ i : A.Node, x ∈ A.ref.rows i.val ∧
    s.val.rows i.val = anchors G s.val.state.B x := by
  obtain ⟨J,d,W,w,h⟩ := hx
  obtain ⟨_,I,_,old,eq⟩ := (A.at_state s).moving_origin A.min w h
  exact ⟨⟨I,s,x,⟨J,d,W,w,h⟩,eq⟩,old,eq⟩

end MovingSystem
end BK9.V3.Partition
