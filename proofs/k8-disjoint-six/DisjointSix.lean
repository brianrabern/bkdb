import DisjointSix.Assembly

namespace BK9

/-- Every eight-clique in a smallest counterexample has a disjoint six-clique. -/
theorem disjoint_six_of_minimum_order {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v ≤ 9) (free : G.CliqueFree 9) (bad : ¬ G.Colorable 8)
    (smaller : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W < Fintype.card V →
      (∀ w, H.degree w ≤ 9) → H.CliqueFree 9 → H.Colorable 8)
    {Q : Finset V} (q : G.IsNClique 8 Q) :
    ∃ S, G.IsNClique 6 S ∧ Disjoint Q S := by
  refine Moon.disjoint_six ⟨⟨degree,free,bad⟩,?_⟩ q
  intro W _ _ H _ h
  exact le_of_not_gt fun lt => h.not_colorable (smaller W H lt h.degree_le h.cliqueFree)

end BK9
