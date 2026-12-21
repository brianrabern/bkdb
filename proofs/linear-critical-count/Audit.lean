import CriticalCount

#print axioms BK9.Linear.linear_count
#print axioms BK9.Linear.linear_count_nine
#print axioms BK9.Linear.count_family
#print axioms BK9.Linear.low_edges

-- Independent formulation with induced Mathlib graphs. A vertex-critical
-- graph fails q colours, and deleting each vertex restores q colours.
open Finset
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v ≤ 9) (bad : ¬ G.Colorable 8)
    (del : ∀ v : V, (G.induce (↑(univ.erase v) : Set V)).Colorable 8) :
    ∃ F : Finset (Finset V), 5 * Fintype.card V ≤ 5304 * F.card ∧
      ∀ S ∈ F, ¬ (G.induce (↑S : Set V)).Colorable 7 ∧
        ∀ v ∈ S, (G.induce (↑(S.erase v) : Set V)).Colorable 7 := by
  have host : BK9.Crit G 8 univ :=
    ⟨mt (BK9.colOn_univ_iff G 8).mp bad, fun v _ => (BK9.colOn_iff G _ 8).mpr (del v)⟩
  refine ⟨_, BK9.Linear.linear_count_nine degree host, ?_⟩
  intro S hS
  have h : BK9.Crit G 7 S := BK9.Linear.mem_criticalSets.mp hS
  exact ⟨mt (BK9.colOn_iff G _ 7).mpr h.1, fun v hv => (BK9.colOn_iff G _ 7).mp (h.2 v hv)⟩
