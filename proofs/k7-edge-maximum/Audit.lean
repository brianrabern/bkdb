import HighSeven

#print axioms BK9.high_seven_of_max_edges
#print axioms V5.B.Bough.alternative

-- In the branch with no eight-clique the outside-contact guarantee applies.
example {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (m : BK9.Mule G) (free : G.CliqueFree 8) :
    ∃ Q, G.IsNClique 7 Q ∧ (∀ v ∈ Q, G.degree v = 9) ∧
      ∀ x ∉ Q, (Q.filter (G.Adj x)).card ≤ 3 := by
  rcases V5.B.Bough.alternative m with ⟨K,hK⟩ | ⟨Q,hQ,p,f⟩
  · exact (free K hK).elim
  · exact ⟨Q,hQ,f,p⟩
