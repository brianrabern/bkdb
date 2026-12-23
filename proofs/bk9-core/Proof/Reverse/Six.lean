import Reverse.Sparsity

/-! A-089 §4 and reverse 006 §1. A non-removable member of the unique
six-clique forces all five other links into the largest retained set. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q O P J : Finset V} {X : Finset (Finset V)} {x y z r : V}


structure UniqueSix (G : SimpleGraph V) [DecidableRel G.Adj] (J Q : Finset V) : Prop where
  sub : Q ⊆ J
  six : G.IsNClique 6 Q
  uniq : ∀ R ⊆ J, G.IsNClique 6 R → R = Q
  delta : ∀ x ∈ J, degIn G J x ≤ 6
  col : ColOn G (J \ Q) 5

namespace UniqueSix


end UniqueSix
end BK9.Reverse
