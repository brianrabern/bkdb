import Eight

/-! Recheck both formulations with fully qualified Mathlib names. -/

example {V : Type*} [DecidableEq V] [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (hΔ : ∀ v, _root_.SimpleGraph.degree G v ≤ 8)
    (hK : _root_.SimpleGraph.CliqueFree G 5) : _root_.SimpleGraph.Colorable G 7 :=
  BK9.Eight.colorable_of_cliqueFree_five hΔ hK

example {V : Type*} [Finite V] (G : _root_.SimpleGraph V)
    (hΔ : ∀ v, (G.neighborSet v).ncard ≤ 8)
    (hK : _root_.SimpleGraph.CliqueFree G 5) : _root_.SimpleGraph.Colorable G 7 :=
  BK9.Eight.colorable_of_cliqueFree_five_finite G hΔ hK

#print axioms BK9.Hyper.four_colour
#print axioms BK9.Eight.colorable_of_cliqueFree_five
#print axioms BK9.Eight.colorable_of_cliqueFree_five_finite
