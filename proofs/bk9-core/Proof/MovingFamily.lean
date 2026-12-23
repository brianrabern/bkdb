import Untouched

/-! # Inputs for the whole restricted family, XV §1

All fields precede any choice of marked tests, forbidden candidates or
minimum. Cross-witness partner uniqueness is a separate proposition.
-/

namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels BK9.V3.Partition
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s : A} {S : Finset V} {P : Finset (Finset V)}

/-- Node incidences in the ambient graph. -/
structure NodePlacement (G : SimpleGraph V) (F : Restriction A N V) : Prop where
  clique : ∀ n, G.IsClique (F.family.pool n : Set V)
  seven : ∀ n, (F.site n).seven = true → CliqueOn G (F.site n).carrier
  four : ∀ s n x, F.family.high s n x → 4 ≤ ((F.site n).carrier \ F.H s).card
  same : ∀ {s x y n k}, F.family.high s n x → y ∈ F.family.occupied s k → G.Adj x y → n = k
  touch : ∀ {s x y n}, F.family.high s n x → y ∈ (F.site n).carrier → y ∈ F.H s →
    x ≠ y → G.Adj x y

/-- Claims about each witness before any contractions. -/
structure LocalInputs (G : SimpleGraph V) (F : Restriction A N V) (s : A)
    (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V) (P : Finset (Finset V)) : Prop where
  witness : Witness G (F.H s) J S
  ore : FiveOreOn J S
  labels : HighLabels J S P
  fixed : ∀ {Q x n}, Q ∈ P → x ∈ Q → x ∉ F.family.pool n
  moving : ∀ {x}, OffHigh J S P x → ∃ n, F.family.high s n x
  lone : LoneHighContact J S P
  protected_low : ∀ {p a b u}, p ∈ protectedSet J S P → OffHigh J S P a → OffHigh J S P b →
    J.Adj p a → J.Adj a b → u ∈ lowPart J 4 S → J.Adj p u →
    ∀ {x n}, OffHigh J S P x → x ∈ F.family.pool n → u ∉ (F.site n).carrier
  cap : ∀ {u a b c}, u ∈ lowPart J 4 S → a ≠ b → a ≠ c → b ≠ c →
    OffHigh J S P a → OffHigh J S P b → OffHigh J S P c →
    J.Adj u a → J.Adj u b → J.Adj u c →
    ∃ x ∈ ({a,b,c} : Finset V), ∃ n, x ∈ F.family.pool n ∧ u ∈ (F.site n).carrier

structure MovingFamily (G : SimpleGraph V) [DecidableRel G.Adj] (F : Restriction A N V) where
  nodes : NodePlacement G F
  bound : ∀ v, G.degree v ≤ 9
  primary : ∀ s, ∃ B, Primary G (F.H s) B
  occurs : A → SimpleGraph V → Finset V → Finset (Finset V) → Prop
  present : ∀ s, ∃ J S P, occurs s J S P
  inputs : ∀ {s J S P} [DecidableRel J.Adj], occurs s J S P → LocalInputs G F s J S P
  source : ∀ s x, F.moving s x →
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj), ∃ S P, occurs s J S P ∧ HighAt J S x

namespace MovingFamily
variable (M : MovingFamily G F) {x y : V}

def pair (s : A) (x y : V) :=
  ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj), ∃ S P T, M.occurs s J S P ∧ LowTriangle J S T x y

def PartnerUnique :=
  ∀ n x, x ∈ F.family.pool n → ∀ s t y z, M.pair s x y → M.pair t x z → y = z

end MovingFamily
end BK9.V3.Slots
