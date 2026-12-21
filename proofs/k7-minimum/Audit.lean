import Seven

open BK9.Reverse
#print axioms BK9.K6Free.colorable_of_cliqueFree_six
#print axioms Minimum.childMinimal
#print axioms Minimum.best
#print axioms MaxSplit.delta
#print axioms Marks.sparse
#print axioms Marks.inequality
#print axioms UniqueSix.nonremovable_bounds
#print axioms rem_neighbors
#print axioms finish
#print axioms Whole.moves
#print axioms Kernel.miss_marks
#print axioms Minimum.overlap
#print axioms Best.moves
#print axioms Minimum.stable
#print axioms Marked.release
#print axioms Block.active
#print axioms Label.no_common
#print axioms Label.return_original
#print axioms Play.paths
#print axioms Displaced.clean
#print axioms Last.shape
#print axioms minimum_seven_of_nested
#print axioms reduction_of_nested
#print axioms BK9.Branch.reduction_of_five
#print axioms BK9.Branch.no_five
#print axioms BK9.Branch.Fork.impossible
#print axioms BK9.Branch.trade_cl3
#print axioms BK9.Branch.Chain.force
#print axioms BK9.Branch.stop_advance
#print axioms BK9.Branch.Base.Plan.tight
#print axioms BK9.Branch.Base.Plan.Motion.first
#print axioms BK9.Branch.Base.Plan.Hit.triangle
#print axioms BK9.Branch.Base.Plan.guide
#print axioms BK9.Branch.walk
#print axioms BK9.Branch.k5minus_of_retInput
#print axioms BK9.Branch.step
#print axioms BK9.Branch.five
#print axioms nested
#print axioms minimum_seven
#print axioms minimum_cases
#print axioms reduction
#print axioms seven_of_minimum_order
#print axioms seven_of_minimum_order_finite
#print axioms obstruction
#print axioms remaining

-- Independent spelling of the target using only fully qualified Mathlib notions.
-- In particular, the smaller graphs are allowed to have seven- and eight-cliques.
example {V : Type} [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (degree : ∀ v, _root_.SimpleGraph.degree G v ≤ 9)
    (free : _root_.SimpleGraph.CliqueFree G 9)
    (bad : ¬ _root_.SimpleGraph.Colorable G 8)
    (smaller : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : _root_.SimpleGraph W)
        [DecidableRel (_root_.SimpleGraph.Adj H)], Fintype.card W < Fintype.card V →
        (∀ w, _root_.SimpleGraph.degree H w ≤ 9) → _root_.SimpleGraph.CliqueFree H 9 →
        _root_.SimpleGraph.Colorable H 8) :
    ∃ Q : Finset V, _root_.SimpleGraph.IsNClique G 7 Q :=
  BK9.Reverse.seven_of_minimum_order degree free bad smaller

example {V : Type*} [Finite V] (G : _root_.SimpleGraph V)
    (degree : ∀ v, (G.neighborSet v).ncard ≤ 9)
    (free : _root_.SimpleGraph.CliqueFree G 9) (bad : ¬ _root_.SimpleGraph.Colorable G 8)
    (smaller : ∀ (W : Type) [Finite W] (H : _root_.SimpleGraph W), Nat.card W < Nat.card V →
        (∀ w, (H.neighborSet w).ncard ≤ 9) → _root_.SimpleGraph.CliqueFree H 9 →
        _root_.SimpleGraph.Colorable H 8) :
    ∃ Q : Finset V, _root_.SimpleGraph.IsNClique G 7 Q :=
  BK9.Reverse.seven_of_minimum_order_finite G degree free bad smaller

-- Also check the direction that would complete BK9 from the two exclusions.
example (seven : Excludes 7) (eight : Excludes 8)
    {V : Type} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (degree : ∀ v, G.degree v ≤ 9)
    (free : G.CliqueFree 9) : G.Colorable 8 :=
  remaining.mpr ⟨seven, eight⟩ V G degree free
