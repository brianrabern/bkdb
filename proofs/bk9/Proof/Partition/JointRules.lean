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

theorem Joint.high (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ W) (hi : 5 ≤ degIn J W x)
    (off : Off k.state.right x) (choice : Large G x ∨ OptionAt G p k.state y)
    (hit : y ∈ anchors G k.state.B x) : x ∈ l.state.B := by
  have a := j.initiate w hx (.high hi off choice hit)
  by_cases large : Large G x
  · exact j.four_choices m a fun _ h =>
      ⟨_,j.initiate w hx (.high hi off (.inl large) h)⟩
  have h : High G k.state.H x := ⟨J,W,w.enlarge sdiff_subset,hx,_,hi⟩
  have d : Departure G k.state x :=
    ⟨h.mem,large,off,h.saves m (j.stage.tied.stable m).primary.flip⟩
  exact j.two_choices m a large (d.high_two m j.stage.tied h)
    fun _ h o => ⟨_,j.initiate w hx (.high hi off (.inr o) h)⟩

theorem Joint.omitted (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ W) (c : CompleteClass G X)
    (xx : x ∈ X) (zx : z ∈ X) (zw : z ∈ W) (diff : x ≠ z) (miss : ¬ J.Adj x z)
    (hit : y ∈ anchors G k.state.B x) : x ∈ l.state.B := by
  have acts (t : V) (h : t ∈ anchors G k.state.B x) :=
    j.initiate w hx (.omitted c xx zx zw diff miss h)
  exact j.four_choices m (acts _ hit) fun _ h => ⟨_,acts _ h⟩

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

theorem Joint.second_extra (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ W)
    (saves : cost G k.state.H = cost G (k.state.H.erase x) + 5)
    (clean : anchors G k.state.H x ⊆ k.state.H \ D)
    (place : ExtraPlace G p k.state x y) (hit : y ∈ anchors G k.state.B x)
    (four : degIn J W x = 4)
    (all : anchors G k.state.H x = insert z (anchors J W x))
    (full : Completes G (anchors G k.state.B x) z) (links : 2 ≤ degIn G (W.erase x) z) :
    x ∈ l.state.B :=
  j.extra m w hx saves clean place hit fun _ _ => .second z four all full links

end BK9.V3.Partition
