import CriticalDensity
import TriangleCut
import SmallCliques

/-!
# Critical graphs whose highs form cliques of at most two vertices are 5-Ore

`CriticalOn.ore_of_small_high_cliques`: let `G` be 5-critical on `S` with all degrees at most 5.
If every vertex of degree 5 has at most one neighbour of degree 5, then `G` is 5-Ore on `S`.

This contains the theorem of Kostochka, Rabern and Stiebitz for independent high vertices.  The proof
combines the density theorem (`CriticalOn.non_ore_bound`: a critical graph that is not 5-Ore has
potential at most 2, that is, at most two more lows than highs) with the colouring theorem
`BK9.SmallCliques.four_colourable`, which uses Mathlib only.
-/

namespace BK9.V3
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V}

/-- A 5-critical graph of maximum degree 5 in which every vertex of degree 5 has at most one
neighbour of degree 5 is 5-Ore. -/
theorem CriticalOn.ore_of_small_high_cliques (h : CriticalOn G S)
    (cap : ∀ v ∈ S, degIn G S v ≤ 5)
    (small : ∀ x ∈ S, degIn G S x = 5 →
      (S.filter (fun y => G.Adj x y ∧ degIn G S y = 5)).card ≤ 1) :
    FiveOreOn G S := by
  by_contra non
  have p2 := h.non_ore_bound non
  rw [h.potential_low_high cap] at p2
  have hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card = 4 ∨ (S.filter (G.Adj v)).card = 5 := by
    intro v hv
    have h4 := h.min_degree hv
    have h5 := cap v hv
    show degIn G S v = 4 ∨ degIn G S v = 5
    omega
  have hK5 : ∀ T : Finset V, T ⊆ S → T.card = 5 → ¬ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b := by
    intro T hT h5 hcl
    have e : T = S := h.five_eq hT h5 hcl
    have hS5 : S.card = 5 := by
      rw [← e]
      exact h5
    have hSc : CliqueOn G S := by
      rw [← e]
      exact hcl
    exact non (FiveOreOn.five hS5 hSc)
  have hp : (S.filter (fun v => (S.filter (G.Adj v)).card = 4)).card ≤
      (S.filter (fun v => (S.filter (G.Adj v)).card = 5)).card + 2 := by
    have p3 : ((S.filter (fun v => (S.filter (G.Adj v)).card = 4)).card : ℤ) -
        ((S.filter (fun v => (S.filter (G.Adj v)).card = 5)).card : ℤ) ≤ 2 := p2
    omega
  exact h.bad (BK9.SmallCliques.four_colourable G S hdeg small hK5 hp)

end BK9.V3
