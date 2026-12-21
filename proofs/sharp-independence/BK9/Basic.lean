import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

open Finset

namespace BK9

/-- Borodin–Kostochka at `Δ = 9`: maximum degree at most 9 and no `K₉` give an 8-colouring. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ 9) → G.CliqueFree 9 → G.Colorable 8

/-- `G` refutes `Statement`. -/
structure Counterexample {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop where
  degree_le : ∀ v, G.degree v ≤ 9
  cliqueFree : G.CliqueFree 9
  not_colorable : ¬ G.Colorable 8

/-! ### Degrees into a set -/

section DegIn

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The neighbours of `v` inside `J` ("anchors" when `J` is the chosen independent set). -/
def anchors (J : Finset V) (v : V) : Finset V := J.filter (G.Adj v)

/-- The number of neighbours of `v` inside `J`. -/
def degIn (J : Finset V) (v : V) : ℕ := (anchors G J v).card

variable {G}

omit [DecidableEq V] in
@[simp] theorem mem_anchors {J : Finset V} {v u : V} :
    u ∈ anchors G J v ↔ u ∈ J ∧ G.Adj v u := by
  simp [anchors]

omit [DecidableEq V] in
theorem degIn_mono {J K : Finset V} (h : J ⊆ K) (v : V) : degIn G J v ≤ degIn G K v :=
  card_le_card (filter_subset_filter _ h)

theorem degIn_union {J K : Finset V} (h : Disjoint J K) (v : V) :
    degIn G (J ∪ K) v = degIn G J v + degIn G K v := by
  unfold degIn anchors
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

omit [DecidableEq V] in
theorem degIn_univ [Fintype V] (v : V) : degIn G univ v = G.degree v := by
  unfold degIn anchors
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp

omit [DecidableEq V] in
theorem degIn_le_degree [Fintype V] (J : Finset V) (v : V) : degIn G J v ≤ G.degree v := by
  rw [← degIn_univ]
  exact degIn_mono (subset_univ J) v

omit [DecidableEq V] in
theorem degIn_pos_iff {J : Finset V} {v : V} : 0 < degIn G J v ↔ ∃ u ∈ J, G.Adj v u := by
  unfold degIn
  rw [card_pos]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, (mem_anchors.mp hu).1, (mem_anchors.mp hu).2⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, mem_anchors.mpr ⟨hu, h⟩⟩

end DegIn

end BK9
