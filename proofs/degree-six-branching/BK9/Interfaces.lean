import BK9.Critical

/-! # Connectivity and low vertices -/

open Finset

namespace BK9

section General

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G[D]` is connected (the empty set counts as connected). -/
def ConnOn (D : Finset V) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∈ D) u v

/-- `G[D]` is connected and stays connected on deleting any one vertex. -/
def TwoConnOn (D : Finset V) : Prop := ConnOn G D ∧ ∀ v ∈ D, ConnOn G (D.erase v)

/-- `D` is a clique. -/
def CliqueOn (D : Finset V) : Prop := ∀ a ∈ D, ∀ b ∈ D, a ≠ b → G.Adj a b

/-- `G[D]` is a cycle of odd length (a triangle is allowed). -/
def OddCycleOn (D : Finset V) : Prop :=
  Odd D.card ∧ 3 ≤ D.card ∧ ConnOn G D ∧ ∀ v ∈ D, degIn G D v = 2

/-- `G[D]` is a Gallai forest: every two-connected induced subgraph is a clique or an odd
cycle. (Equivalently, every block is.) -/
def GallaiOn (D : Finset V) : Prop := ∀ B ⊆ D, TwoConnOn G B → CliqueOn G B ∨ OddCycleOn G B

/-- The vertices of degree exactly `k` in `G[H]`. -/
def lowPart (k : ℕ) (H : Finset V) : Finset V := H.filter fun v => degIn G H v = k

/-- **Gallai's low-vertex theorem**, as a statement about `G`. -/
def LowGallai (k : ℕ) : Prop := ∀ H, Crit G k H → GallaiOn G (lowPart G k H)

end General

end BK9
