import Reverse.Minimum

/-! Splits in A-089 §1. D determines H up to equality by complementation.
The hole belongs to H. A vertex of H is removable when its omission suffices. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D H : Finset V} {x y z : V}

def Split (G : SimpleGraph V) (D : Finset V) : Prop :=
  ColOn G D 5 ∧ (removable G Dᶜ 3).Nonempty

def MaxSplit (G : SimpleGraph V) (D : Finset V) : Prop :=
  Split G D ∧ ∀ E, Split G E → D.card ≤ E.card


end BK9.Reverse
