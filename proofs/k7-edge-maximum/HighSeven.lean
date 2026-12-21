import HighSeven.Assembly

namespace BK9

/-- Minimize order, then maximize the edge count among counterexamples on this
vertex set. The seven degree-nine vertices can be chosen all in an eight-clique
or with each outside vertex adjacent to at most three of the seven. -/
theorem high_seven_of_max_edges {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v ≤ 9) (free : G.CliqueFree 9) (bad : ¬ G.Colorable 8)
    (smaller : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W < Fintype.card V →
      (∀ w, H.degree w ≤ 9) → H.CliqueFree 9 → H.Colorable 8)
    (most : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], (∀ w, H.degree w ≤ 9) →
      H.CliqueFree 9 → ¬ H.Colorable 8 → H.edgeFinset.card ≤ G.edgeFinset.card) :
    ∃ Q, G.IsNClique 7 Q ∧ (∀ v ∈ Q, G.degree v = 9) ∧
      ((∃ K, G.IsNClique 8 K ∧ Q ⊆ K) ∨ ∀ x ∉ Q, (Q.filter (G.Adj x)).card ≤ 3) := by
  have m : Mule G := by
    refine ⟨⟨degree, free, bad⟩, ?_, ?_⟩
    · intro W _ _ H _ h
      exact le_of_not_gt fun lt => h.not_colorable (smaller W H lt h.degree_le h.cliqueFree)
    · intro H _ h
      exact most H h.degree_le h.cliqueFree h.not_colorable
  rcases V5.B.Bough.alternative m with ⟨K,hK⟩ | ⟨Q,hQ,pure,full⟩
  · obtain ⟨Q,sub,hQ,full⟩ := F.eight_high (Reverse.minimum_of_mule m) hK
    exact ⟨Q,hQ,full,.inl ⟨K,hK,sub⟩⟩
  · exact ⟨Q,hQ,full,.inr pure⟩

end BK9
