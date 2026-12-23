import Reverse.Six

/-! Local comparison of A-089's two choices at the unique six-clique.
Instead of a second optimisation kernel, use the score on J including
the six-clique. It differs from twice B in the note by a constant ten. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q P L J : Finset V} {X Y Z : Finset (Finset V)} {r x : V}

def Hit (Q P : Finset V) : Prop := ¬ Disjoint Q P

/-- Only the intersection consequence of A-045 needed for comparing scores. -/
def Parts (G : SimpleGraph V) : Prop :=
  ∀ A B C, G.IsNClique 6 A → G.IsNClique 6 B → G.IsNClique 6 C →
    Hit A B → Hit B C → Hit A C


structure Whole (G : SimpleGraph V) [DecidableRel G.Adj] (J Q : Finset V) : Prop
    extends UniqueSix G J Q where
  parts : Parts G
  trace : ∀ K, G.IsNClique 6 K → Hit K Q → K ∩ J ⊆ Q

namespace Whole


end Whole
end BK9.Reverse
