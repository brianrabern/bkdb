import SplitOrder

/-! # Local inputs for the large orders in XV §4

These hypotheses concern the reduced graph N at one fixed minimum.
The exceptional predicate is on the nodes of the surviving moving highs,
pulled back to their rows. None follows just from being low-split.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V]

/-- This high belongs to a nontrivial clique of highs. -/
def PairedHigh (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (a : V) :=
  HighAt G S a ∧ ∃ b, HighAt G S b ∧ G.Adj a b

/-- Three distinct high contacts at u, all with high mates in N. -/
structure SeesThree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u a b c : V) :
    Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  ha : PairedHigh G S a
  hb : PairedHigh G S b
  hc : PairedHigh G S c
  ua : G.Adj u a
  ub : G.Adj u b
  uc : G.Adj u c

/-- The two discard constraints from XV §3 for intact terminal pairs. -/
structure TerminalSlots (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (E : V → Prop) : Prop where
  mandatory : ∀ {T a b}, LowTriangle G S T a b → E a ∨ E b
  discard : ∀ {T U a b c d}, LowTriangle G S T a b → LowTriangle G S U c d →
    G.Adj a c → E b ∨ E d

/-- Remaining local input from the node counts and the cap.

An isolated terminal tip whose neighbours all see another high can
have only red extra candidates. The red count and the special reservations
are needed to conclude that its node is nonexceptional.

A low on an edge of two lows each seeing three paired highs remains
unexpanded. It must complete one opposite four by the cap, and hence
see both ends of a nonexceptional high pair. -/
structure ReservedOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (E : V → Prop) : Prop extends TerminalSlots G S E where
  isolated : ∀ {T a b}, LowTriangle G S T a b →
    (∀ z, HighAt G S z → ¬ G.Adj a z) →
    (∀ u ∈ S, G.Adj a u → ∃ z, HighAt G S z ∧ z ≠ a ∧ G.Adj u z) → ¬ E a
  completion : ∀ {u v a b c i j k}, u ∈ lowPart G 4 S → v ∈ lowPart G 4 S → G.Adj u v →
    SeesThree G S u a b c → SeesThree G S v i j k →
    ∃ x ∈ ({a,b,c} : Finset V), ∃ y ∈ ({a,b,c} : Finset V),
      G.Adj x y ∧ ¬ E x ∧ ¬ E y

end BK9.V3
