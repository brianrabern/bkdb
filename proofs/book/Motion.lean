import FullRows

/-! # The finite action system, up to the witness boards at sinks -/

namespace ThreeEdges
open Finset SimpleGraph BK9 Relation
namespace Support.Policy
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}

abbrev State (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V) (K : Holds V) :=
  {s // (P.chosen G r).current K s}

def step (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V)
    (K : Holds V) (b : Bool) (u v : P.State G r K) := P.Move G r K b u.val v.val

theorem lift_path (c : (P.chosen G r).current K s) (path : ReflTransGen (P.Move G r K b) s t) :
    ∃ h, ReflTransGen (P.step G r K b) ⟨s,c⟩ ⟨t,h⟩ := by
  induction path with
  | refl => exact ⟨c,.refl⟩
  | tail _ e ih =>
    obtain ⟨_,p⟩ := ih
    have h := e
    obtain ⟨_,_,_,_,_,_,_,next⟩ := h
    exact ⟨next,p.tail e⟩

theorem sink_raw {u : P.State G r K} (h : Sink (P.step G r K b) u) :
    Sink (P.Move G r K b) u.val := by
  intro t path
  obtain ⟨c,p⟩ := lift_path u.property path
  exact (h _ p).lift Subtype.val (fun _ _ e => e)

def Boards (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V)
    (K : Holds V) :=
  ∀ b (s : P.State G r K), Sink (P.Move G r K b) s.val →
    Nonempty (Side G (fun u => u.val b) (P.step G r K b) s)

theorem Selected.actions (sel : P.Selected G r K) (boards : P.Boards G r K) :
    Nonempty (Actions G (P.chosen G r) K) := by
  classical
  obtain ⟨s,cs⟩ := sel.separated.realized.2
  exact ⟨⟨P.State G r K,Fintype.ofFinite _,⟨s,cs⟩,Subtype.val,Subtype.property,
    P.step G r K,fun _ _ _ e => Move.legal e,fun b u h => boards b u (sink_raw h)⟩⟩

end Support.Policy

/-- A sufficient endgame input for moves at clear or large non-detachable highs. -/
def BoardsInput : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Reverse.Minimum G → ∀ (P : Support.Policy V) (r : Sides V) (K : Holds V),
      P.Selected G r K → P.Boards G r K

theorem from_boards (boards : BoardsInput) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k :=
  from_actions (fun V _ _ G _ m P r K sel => sel.actions (boards V G m P r K sel)) k hk

#print axioms Support.Policy.Selected.actions
#print axioms from_boards
#check @from_boards
end ThreeEdges
