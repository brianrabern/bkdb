import OtherTriangle

/-! # Inputs needed when comparing different states, XV §§5–6

These statements concern individual rows at a later occurrence. They
are separate obligations on the exchange and initiation machinery.
-/

namespace BK9.V3.Slots
open Finset SimpleGraph BK9.V3.Partition
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G : SimpleGraph V} [DecidableRel G.Adj]

def GainFive (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (u : V) :=
  cost G H = cost G (H.erase u) + 5

/-- Either witness localizes the row outside every H label in the fixed
book. The occurrence supplying this evidence may differ from the state
at which the gain is observed. -/
inductive OffLabelEvidence (M : MovingFamily G F) (u : V) : Prop where
  | terminal {s J S P T x y X Y} [DecidableRel J.Adj] :
      M.occurs s J S P → LowTriangle J S T x y → u ∈ T →
      x ∈ F.family.pool X → y ∈ F.family.pool Y → OffLabelEvidence M u
  | three {s J S P a b c i j k} [DecidableRel J.Adj] :
      M.occurs s J S P → u ∈ lowPart J 4 S → a ≠ b → a ≠ c → b ≠ c →
      a ∈ F.family.occupied s i → b ∈ F.family.occupied s j → c ∈ F.family.occupied s k →
      J.Adj u a → J.Adj u b → J.Adj u c → OffLabelEvidence M u

/-- Node membership tests after moving an option from H to B.
These statements are only used for fixed members of the carrier. -/
structure LaterComparisons (M : MovingFamily G F) : Prop extends EndPlacement M where
  member : ∀ {s n u w}, w ∈ F.family.occupied s n → u ∈ F.H s → u ∈ (F.site n).carrier →
    (∀ k, u ∉ F.family.pool k) → G.Adj u w
  opposite_at : ∀ {s n u b}, u ∈ F.H s → (∀ k, u ∉ F.family.pool k) → GainFive G (F.H s) u →
    b ∈ F.family.pool n → b ∉ F.H s → G.Adj u b → OffLabelEvidence M u → u ∈ (F.site n).carrier
  label_gain : ∀ {s t J S P Q U}, M.occurs t J S P → Q ∈ P → U ⊆ Q → U.card = 3 →
    U ⊆ F.H s → (∀ u ∈ U, GainFive G (F.H s) u) → False

/-- Inputs for the remaining comparisons in XIII §2 and XV §6. Here l,b
are the moving ends of a terminal on U at t. The row u is fixed. At s,
x and l occupy X together. The extra contact with X at t forces u onto
the partner's node Y by the missing-contact test. The last two fields
express the cyclic contact gained there and the initiation test for
the two other triangle rows. -/
structure Reentry (M : MovingFamily G F) : Prop where
  missing : ∀ {s t I W P U l b x u X Y} [DecidableRel I.Adj], M.occurs t I W P →
    LowTriangle I W U l b → u ∈ U → b ∈ F.family.pool Y → (F.site X).seven = false →
    F.family.occupied s X = {x,l} → x ≠ l → G.Adj u x → u ∉ (F.site X).carrier →
    u ∈ (F.site Y).carrier
  cyclic : ∀ {s t J S P I W Q U l b u X Y w} [DecidableRel I.Adj] [DecidableRel J.Adj],
    M.occurs s J S P → M.occurs t I W Q → LowTriangle I W U l b → u ∈ U →
    u ∈ lowPart J 4 S → l ∈ F.family.occupied s X → b ∈ F.family.pool Y →
    u ∈ (F.site Y).carrier → w ∈ F.family.occupied s Y → w ∉ anchors J S u →
    J.Adj u l → GainFive G (F.H s) u
  initiation : ∀ {s t J S P I W Q U l b u X Y w} [DecidableRel I.Adj] [DecidableRel J.Adj],
    M.occurs s J S P → M.occurs t I W Q → LowTriangle I W U l b → u ∈ U →
    u ∈ lowPart J 4 S → l ∈ F.family.occupied s X → b ∈ F.family.pool Y →
    u ∈ (F.site Y).carrier → w ∈ F.family.occupied s Y → GainFive G (F.H s) u →
    anchors G (F.H s) u = insert w (anchors J S u) → J.Adj u l →
    U.erase u ⊆ anchors J S u → False

end BK9.V3.Slots
