import LowExtra

/-! # X §4. Minimal input from a missing member edge in XII §3 -/

namespace BK9.V3.Static
open Finset SimpleGraph

/-- A highlighted nonedge xy inside one order-four group X. The receipt
condition is required only on order-four groups, without a clique hypothesis
on any other group. -/
structure Omitted {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finset (Finset V)) (X : Finset V) (x y : V) : Prop
    extends StaticCore G S P where
  single : ∀ Q ∈ P, Q.card = 4 → ∀ v ∈ S \ Q, degIn G Q v ≤ 1
  zero : ∀ Q ∈ P, Q.card = 4 → ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ¬G.Adj u v → receipts G S P u = 0
  group_four : X ∈ eights P
  first : x ∈ X
  second : y ∈ X
  ne : x ≠ y
  missing : ¬ G.Adj x y

end BK9.V3.Static
