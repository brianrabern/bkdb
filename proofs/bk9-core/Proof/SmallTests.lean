import ResidualFour

/-! # Remaining inputs at protected displays, XV §5

The node and isolation exclusions come from XIV. The active cap and
candidate restriction are the indicated uses of VIII §4 and XV §1.
None of these inputs follows just from a split or the matching.
-/

namespace BK9.V3
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V]

/-- Contact with a moving tip at another mark. -/
def Arrow (J : SimpleGraph V) (m : V → V) (i j : V) := J.Adj i (m j)

/-- The protected and moving tips of a mixed edge are the two
completions of its node. Both count as active. -/
def MixedEnd (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V)
    (P : Finset (Finset V)) (m : V → V) (a : V) : Prop :=
  ∃ i ∈ protectedSet J S P, ∃ j ∈ protectedSet J S P, Arrow J m i j ∧ (a = i ∨ a = m j)

/-- The edge exclusions in XIV §4 and their consequences in VIII §4. -/
structure DisplayEdges (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V)
    (P : Finset (Finset V)) (m : V → V) : Prop where
  protected_apart : ∀ {i j}, i ∈ protectedSet J S P → j ∈ protectedSet J S P → ¬ J.Adj i j
  isolated : ∀ {i j}, i ∈ protectedSet J S P → j ∈ protectedSet J S P →
    J.Adj (m i) (m j) → (∀ a, HighAt J S a → ¬ J.Adj i a) →
    (∀ a, HighAt J S a → ¬ J.Adj j a) → False
  mixed : ∀ {i j}, i ∈ protectedSet J S P → j ∈ protectedSet J S P →
    Arrow J m i j → ∀ a, HighAt J S a → J.Adj (m j) a → a = i
  active : ∀ {u a b c}, u ∈ lowPart J 4 S → a ≠ b → a ≠ c → b ≠ c →
    MixedEnd J S P m a → MixedEnd J S P m b → MixedEnd J S P m c →
    J.Adj u a → J.Adj u b → J.Adj u c → False

/-- The two small parent exclusions. The cardinality counts protected
labels, each carrying a high. No larger order is excluded here. -/
structure SmallParents (S : Finset V) (P : Finset (Finset V)) : Prop where
  nine : S.card = 9 → P.card = 1 → False
  thirteen : S.card = 13 → P.card = 2 → False

namespace Slots
variable {A N : Type*}

/-- At a protected tip with a moving neighbour the other contact cannot
be a candidate on a moving node. -/
def NoCandidateLow (F : Restriction A N V) (J : SimpleGraph V) [DecidableRel J.Adj]
    (S : Finset V) (P : Finset (Finset V)) : Prop :=
  ∀ {i a u}, i ∈ protectedSet J S P → OffHigh J S P a → J.Adj i a →
    u ∈ lowPart J 4 S → J.Adj i u → ∀ n, u ∉ F.family.pool n

end Slots
end BK9.V3
