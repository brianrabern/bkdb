import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

open Finset

namespace BK9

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
