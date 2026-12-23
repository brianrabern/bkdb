import BK9.Descent
import BK9.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Shared interface

Definitions and the basic consequences of minimality used by several later files.

Results that are still unproved here, or are quoted from the literature, are `Prop`s (`NoSix`,
`LowGallai`, `ClawFreeBK`, …).  A theorem that needs one takes it as an explicit hypothesis.  None
is ever an `axiom`.
-/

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

/-- Property (T): no triangle has six common neighbours. -/
def NoSix : Prop := ∀ a b c : V, G.Adj a b → G.Adj a c → G.Adj b c →
  ∀ S : Finset V, (∀ s ∈ S, G.Adj s a ∧ G.Adj s b ∧ G.Adj s c) → S.card ≤ 5


end General


/-! ### Degrees and colourings of induced subgraphs -/

section Induce

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
theorem degree_induce_eq_degIn (R : Finset V) (v : (↑R : Set V)) [Fintype (↑R : Set V)]
    [DecidableRel (G.induce (↑R : Set V)).Adj] :
    (G.induce (↑R : Set V)).degree v = degIn G R v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, degIn,
    ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext u
  simp only [mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
    Function.Embedding.subtype_apply, mem_anchors, Subtype.exists, mem_coe]
  constructor
  · rintro ⟨x, hx, hadj, rfl⟩; exact ⟨hx, hadj⟩
  · rintro ⟨hx, hadj⟩; exact ⟨u, hx, hadj, rfl⟩

end Induce

/-! ### What minimality gives -/

section Minimality

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]


end Minimality

end BK9
