import MarkedPayment

/-! # Label inputs for a protected tip with a candidate contact -/

namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels BK9.V3.Partition
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- These are separate inputs about the restriction. The last two fields
concern a protected tip p with an adjacent occupied candidate. In XV §5.3
the candidate excludes case 3 by reference attachment. Uniqueness of the
opposite completion keeps that four fixed and prevents a gain of five
at a member of its label triangle. -/
structure LabelTests (M : MovingFamily G F) : Prop where
  fixed : FixedLabels M
  seven : ∀ s n, (F.site n).seven = true → 4 ≤ ((F.site n).carrier \ F.H s).card
  moving : ∀ {s t J I S W P Q T R x y X Y} [DecidableRel I.Adj],
    M.occurs s J S P → T ∈ P → M.occurs t I W Q → LowTriangle I W R x y →
    x ∈ F.family.pool X → y ∈ F.family.pool Y → Disjoint T R
  misses : ∀ {s J S P p T y a n} [DecidableRel J.Adj], M.occurs s J S P → insert p T ∈ P → LowTriangle J S T p y → HighAt J S p →
    a ∈ F.family.occupied s n → G.Adj p a → ∀ u ∈ T, ¬ G.Adj a u
  unchanged : ∀ {s J S P p T y a n} [DecidableRel J.Adj], M.occurs s J S P →
    insert p T ∈ P → LowTriangle J S T p y → HighAt J S p → a ∈ F.family.occupied s n → G.Adj p a →
    ∀ t, a ∈ F.H t → anchors G (F.H t) p ⊆ anchors G (F.H s) p
  spare : ∀ {s J S P p T y a n} [DecidableRel J.Adj], M.occurs s J S P →
    insert p T ∈ P → LowTriangle J S T p y → HighAt J S p → a ∈ F.family.occupied s n → G.Adj p a →
    ∀ t, a ∈ F.H t → ∀ u ∈ T, ¬ GainFive G (F.H t) u

end BK9.V3.Slots
