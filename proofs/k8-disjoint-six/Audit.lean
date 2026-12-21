import DisjointSix

#print axioms BK9.disjoint_six_of_minimum_order
#print axioms Moon.disjoint_six

-- Excluding a six-clique in the complement of Q now discharges this case.
example {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (m : BK9.Reverse.Minimum G) {Q : Finset V}
    (q : G.IsNClique 8 Q) (exterior : ∀ K : Finset V, Disjoint Q K → ¬ G.IsNClique 6 K) :
    False := by
  obtain ⟨S,hS,h⟩ := Moon.disjoint_six m q
  exact exterior S h hS
