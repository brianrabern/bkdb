import Partition.JointChoices

/-! # A353 v2 VIII §1. Which initiating rows were originally on B -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {p : Position V} {D W X : Finset V}
  {l k : Lift V} {x y z : V}

theorem Joint.initiate (j : Joint G p D l k)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ W) (rule : Rule G J p k.state D W x y) :
    Initiate G p D k.state x y (k.state.turn x y) :=
  ⟨j.stage.tied,j.stage.declared,⟨J,W,w,hx,_,rule⟩,rfl⟩


/-- The first two additional tests do not depend on the entrant. The
third needs Joint.specified unless the extra link is verified for all choices. -/
theorem Joint.extra (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ W)
    (saves : cost G k.state.H = cost G (k.state.H.erase x) + 5)
    (clean : anchors G k.state.H x ⊆ k.state.H \ D)
    (place : ExtraPlace G p k.state x y) (hit : y ∈ anchors G k.state.B x)
    (test : ∀ t ∈ anchors G k.state.B x, Additional G J k.state D W x t) :
    x ∈ l.state.B := by
  have a := j.initiate w hx (.additional saves clean place hit (test _ hit))
  rcases place with big | ⟨small,off,count,many,_⟩
  · exact j.four_choices m a fun _ h =>
      ⟨_,j.initiate w hx (.additional saves clean (.inl big) h (test _ h))⟩
  exact j.two_choices m a small many fun _ h opt =>
    ⟨_,j.initiate w hx (.additional saves clean (.inr ⟨small,off,count,many,opt⟩) h (test _ h))⟩

theorem Joint.first_extra (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ W)
    (saves : cost G k.state.H = cost G (k.state.H.erase x) + 5)
    (place : ExtraPlace G p k.state x y) (hit : y ∈ anchors G k.state.B x)
    (inside : anchors G k.state.H x ⊆ W) : x ∈ l.state.B :=
  j.extra m w hx saves (inside.trans w.sub) place hit fun _ _ => .first inside


end BK9.V3.Partition
