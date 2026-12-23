import LocalShape

/-! # The simultaneous board leaves just the local witness alternatives -/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
namespace Support.Policy
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r : Sides V} {b : Bool} {K : Holds V}
    {h : P.State G r K}

def Alternatives (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V)
    (K : Holds V) :=
  ∀ b s, (P.chosen G r).current K s → Sink (P.Move G r K b) s →
    ∀ (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V), Witness G (s b) J W →
      (∃ L x, Nonempty (ThreeEdges.Terminal G (W.erase x) L x)) ∨
        Nonempty (P.LocalShape G s b J W)

theorem Layout.inputs (l : P.Layout G r K b h) (m : Reverse.Minimum G)
    (sel : P.Selected G r K) (sink : Sink (P.Move G r K b) h.val)
    (alt : P.Alternatives G r K) : l.board.Inputs G := by
  refine ⟨l.rules m sel sink,?_⟩
  intro _ j _
  rcases alt b _ j.pos.state.property (sink_at sink j.pos.path) _ _ j.witness with term | shape
  · exact .inl term
  obtain ⟨d⟩ := shape
  exact .inr (j.reduce m sel sink d)

/-- All critical subgraphs occur. Every move has such a witness, and
failure of four-colourability supplies one by minimality. -/
theorem Selected.boards (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (alt : P.Alternatives G r K) : P.Boards G r K := by
  classical
  intro b h sink
  obtain ⟨l⟩ := layout_exists h b
  refine ⟨⟨l.Place,Finset V,l.Position,l.Report,inferInstance,inferInstance,⟨l.initial⟩,
    l.board,l.inputs m sel sink alt,Layout.Position.state,?_,?_,?_⟩⟩
  · intro p
    obtain ⟨c,e⟩ := lift_path h.property p.path
    exact e
  · intro p u move
    obtain ⟨J,dec,W,x,w,d,_,_⟩ := move
    exact ⟨⟨p,J,dec,W,d.witness⟩,rfl⟩
  intro p fail
  obtain ⟨W,sub,J,le,crit,_⟩ := exists_criticalOn fail
  exact ⟨⟨p,J,Classical.decRel _,W,sub,le,crit⟩,rfl⟩

end Support.Policy

/-- Only a single critical witness at a time remains to be analysed. -/
def WitnessInput : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Reverse.Minimum G → ∀ (P : Support.Policy V) (r : Sides V) (K : Holds V),
      P.Selected G r K → P.Alternatives G r K

theorem from_witnesses (cases : WitnessInput) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k :=
  from_boards (fun V _ _ G _ m P r K sel => sel.boards m (cases V G m P r K sel)) k hk

#print axioms Support.Policy.Selected.boards
#print axioms from_witnesses
#check @from_witnesses
end ThreeEdges
