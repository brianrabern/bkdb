import Hyper.K5Minus

/-!
# The graph O₅ as a component of a hypergraph (v3 note A-019)

`O₅` has nine vertices: a triangle `t₁ t₂ t₃`, two non-adjacent vertices `x, y` each joined to the
whole triangle, and a four-clique `f₁ f₂ g₁ g₂` with `x` joined to `f₁, f₂` and `y` to `g₁, g₂`.
It has 19 edges, needs five colours, and loses that property when any vertex is deleted.

`IsO5 E …` says these 19 two-element sets are edges of `E` and no other edge of `E` meets the nine
vertices: the nine vertices form a component consisting solely of ordinary edges.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- The 19 edges of `O₅`. -/
def o5Edges (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) : Finset (Finset V) :=
  {{t₁, t₂}, {t₁, t₃}, {t₂, t₃}, {x, t₁}, {x, t₂}, {x, t₃}, {y, t₁}, {y, t₂}, {y, t₃},
    {f₁, f₂}, {f₁, g₁}, {f₁, g₂}, {f₂, g₁}, {f₂, g₂}, {g₁, g₂},
    {x, f₁}, {x, f₂}, {y, g₁}, {y, g₂}}

/-- The nine vertices of `O₅`. -/
def o5Verts (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) : Finset V := {t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂}

/-- The nine vertices are distinct, the 19 edges are edges of `E`, and every edge of `E` meeting
the nine vertices is one of the 19. -/
structure IsO5 (E : Finset (Finset V)) (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) : Prop where
  nodup : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup
  sub : o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ ⊆ E
  comp : ∀ e ∈ E, (∃ u ∈ e, u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) →
    e ∈ o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂

/-- `E` has an `O₅` component. -/
def HasO5 (E : Finset (Finset V)) : Prop :=
  ∃ t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂

/-- `E` has an ordinary five-clique. -/
def HasK5 (E : Finset (Finset V)) : Prop := ∃ Q : Finset V, Q.card = 5 ∧ OClique E Q

end BK9.Hyper
