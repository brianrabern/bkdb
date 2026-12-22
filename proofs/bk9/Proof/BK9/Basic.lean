import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

/-!
# The statement, counterexamples, and colourings of vertex subsets

* `Statement` is the statement the project aims at.  It is a definition, **not** a theorem here.
* `Mule` is a counterexample with fewest vertices and, among those, most edges.
* `ColOn G H k` says that `G[H]` is `k`-colourable, phrased with colours in `ℕ` so that no
  subtypes are needed; `colOn_iff` connects it to Mathlib's `Colorable`.
* `Crit G k H` says that `G[H]` is not `k`-colourable but loses this on deleting any vertex.
  (In the notes: "vertex-critical `(k+1)`-chromatic".)
-/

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

/-- A counterexample with fewest vertices and, among those, most edges ("9-mule" in the notes). -/
structure Mule {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop extends Counterexample G where
  fewest : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Counterexample H → Fintype.card V ≤ Fintype.card W
  most : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
    Counterexample H → H.edgeFinset.card ≤ G.edgeFinset.card

/-- If `Statement` fails, a mule exists. -/
theorem exists_mule (h : ¬ Statement) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), Mule G := by
  classical
  let P : ℕ → Prop := fun n => ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj), Counterexample G ∧ Fintype.card V = n
  have hP : ∃ n, P n := by
    unfold Statement at h
    push Not at h
    obtain ⟨V, i1, i2, G, i3, h1, h2, h3⟩ := h
    exact ⟨_, V, i1, i2, G, i3, ⟨h1, h2, h3⟩, rfl⟩
  obtain ⟨V, i1, i2, G₀, i3, hG₀, hcard⟩ := Nat.find_spec hP
  let Q : ℕ → Prop := fun m => ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    Counterexample G ∧ G.edgeFinset.card = m
  have hbound : ∀ m, Q m → m ≤ (Fintype.card V).choose 2 := by
    rintro m ⟨G, i, -, rfl⟩
    exact G.card_edgeFinset_le_card_choose_two
  have hQ : ∃ m, Q m := ⟨_, G₀, i3, hG₀, rfl⟩
  obtain ⟨m₀, hm₀⟩ := hQ
  have hspec := Nat.findGreatest_spec (P := Q) (hbound m₀ hm₀) hm₀
  obtain ⟨G, i4, hG, hm⟩ := hspec
  refine ⟨V, i1, i2, G, i4, hG, ?_, ?_⟩
  · intro W _ _ H _ hH
    rw [hcard]
    exact Nat.find_min' hP ⟨W, inferInstance, inferInstance, H, inferInstance, hH, rfl⟩
  · intro H _ hH
    rw [hm]
    have hq : Q H.edgeFinset.card := ⟨H, _, hH, rfl⟩
    exact Nat.le_findGreatest (hbound _ hq) hq

/-! ### Colouring a set of vertices -/

section ColOn

variable {V : Type*} (G : SimpleGraph V)

/-- `G[H]` has a proper colouring with the colours `0, …, k - 1`. -/
def ColOn (H : Finset V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ H, c v < k) ∧ ∀ u ∈ H, ∀ v ∈ H, G.Adj u v → c u ≠ c v

theorem colOn_iff (H : Finset V) (k : ℕ) :
    ColOn G H k ↔ (G.induce (↑H : Set V)).Colorable k := by
  classical
  constructor
  · rintro ⟨c, hk, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v.1, hk v.1 v.2⟩) ?_⟩
    intro u v huv heq
    exact hc u.1 u.2 v.1 v.2 huv (congrArg Fin.val heq)
  · rintro ⟨f⟩
    refine ⟨fun v => if h : v ∈ H then (f ⟨v, h⟩).val else 0, ?_, ?_⟩
    · intro v hv
      simp only [hv, dite_true]
      exact (f ⟨v, hv⟩).isLt
    · intro u hu v hv huv
      simp only [hu, hv, dite_true]
      intro heq
      have hadj : (G.induce (↑H : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      exact f.valid hadj (Fin.ext heq)

theorem colOn_univ_iff [Fintype V] (k : ℕ) : ColOn G univ k ↔ G.Colorable k := by
  constructor
  · rintro ⟨c, hk, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v, hk v (mem_univ v)⟩) ?_⟩
    intro u v huv heq
    exact hc u (mem_univ u) v (mem_univ v) huv (congrArg Fin.val heq)
  · rintro ⟨f⟩
    exact ⟨fun v => (f v).val, fun v _ => (f v).isLt,
      fun u _ v _ huv heq => f.valid huv (Fin.ext heq)⟩

variable {G}

theorem ColOn.mono {H H' : Finset V} {k : ℕ} (h : ColOn G H' k) (hs : H ⊆ H') : ColOn G H k := by
  obtain ⟨c, hk, hc⟩ := h
  exact ⟨c, fun v hv => hk v (hs hv), fun u hu v hv => hc u (hs hu) v (hs hv)⟩

variable (G) in
/-- `G[H]` is not `k`-colourable, but `G[H] - v` is for every `v ∈ H`. -/
def Crit [DecidableEq V] (k : ℕ) (H : Finset V) : Prop :=
  ¬ ColOn G H k ∧ ∀ v ∈ H, ColOn G (H.erase v) k

/-- Every set that is not `k`-colourable contains a critical one. -/
theorem exists_crit [DecidableEq V] {k : ℕ} (D : Finset V) (hD : ¬ ColOn G D k) :
    ∃ H ⊆ D, Crit G k H := by
  induction D using Finset.strongInduction with
  | H D ih =>
    by_cases h : ∀ v ∈ D, ColOn G (D.erase v) k
    · exact ⟨D, Subset.rfl, hD, h⟩
    · push Not at h
      obtain ⟨v, hv, hcol⟩ := h
      obtain ⟨H, hH, hcrit⟩ := ih _ (erase_ssubset hv) hcol
      exact ⟨H, hH.trans (erase_subset _ _), hcrit⟩

end ColOn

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
