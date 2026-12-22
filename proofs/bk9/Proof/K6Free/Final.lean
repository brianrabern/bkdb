import K6Free.Reference
import K6Free.MatchingGraph
import Hyper.Matching

/-!
# The K₆-free theorem (v3 note A-021), with nothing assumed

`k6free_colorable_final`: a finite graph with maximum degree at most nine and no `K₆` is
8-colourable.  `k6free_colorable_finite` is the same statement with no decidability assumptions
(degree as the number of neighbours).
-/

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorem (A-021).**  If every vertex of the finite graph `G` has degree at most nine and `G`
has no clique on six vertices, then `G` is 8-colourable. -/
theorem k6free_colorable_final (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) :
    G.Colorable 8 :=
  k6free_colorable_of_matching (matchingTheorem_of_hyper BK9.Hyper.hyperMatching) hΔ hK

/-- The same theorem with no decidability assumptions: a graph on a finite vertex set in which
every vertex has at most nine neighbours and there is no clique on six vertices is
8-colourable. -/
theorem k6free_colorable_finite {V : Type*} [Finite V] (G : SimpleGraph V)
    (hΔ : ∀ v, (G.neighborSet v).ncard ≤ 9) (hK : G.CliqueFree 6) : G.Colorable 8 := by
  classical
  have := Fintype.ofFinite V
  refine k6free_colorable_final (G := G) (fun v => ?_) hK
  have h := hΔ v
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card,
    SimpleGraph.card_neighborSet_eq_degree] at h

end BK9.K6Free
