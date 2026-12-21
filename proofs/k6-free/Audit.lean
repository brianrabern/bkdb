import BK9

/-! Recheck both formulations with fully qualified Mathlib names. -/

example {V : Type*} [DecidableEq V] [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (hΔ : ∀ v, _root_.SimpleGraph.degree G v ≤ 9)
    (hK : _root_.SimpleGraph.CliqueFree G 6) : _root_.SimpleGraph.Colorable G 8 :=
  BK9.K6Free.colorable_of_cliqueFree_six hΔ hK

example {V : Type*} [Finite V] (G : _root_.SimpleGraph V)
    (hΔ : ∀ v, (G.neighborSet v).ncard ≤ 9)
    (hK : _root_.SimpleGraph.CliqueFree G 6) : _root_.SimpleGraph.Colorable G 8 :=
  BK9.K6Free.colorable_of_cliqueFree_six_finite G hΔ hK

#print axioms BK9.Hyper.four_colour
#print axioms BK9.Hyper.hyperMatching
#print axioms BK9.K6Free.referenceState
#print axioms BK9.K6Free.colorable_of_cliqueFree_six
#print axioms BK9.K6Free.colorable_of_cliqueFree_six_finite
