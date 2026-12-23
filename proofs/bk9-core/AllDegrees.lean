import BorodinKostochka
import Hitting

/-!
# Borodin–Kostochka at every maximum degree at least nine

`BK9.borodin_kostochka`: for every `k ≥ 9`, a finite graph with all degrees at most `k` and no
`k`-clique has a proper colouring with `k - 1` colours.

The case `k = 9` is `BK9.borodin_kostochka_nine`.  The step from `k` to `k + 1` (`Bridge.step`)
removes a maximal independent set that meets every `k`-clique; such a set exists by the hitting
lemma `BK9.Hit.hitting`, which rests on `BK9.Transversal.independent_transversal`.
-/

namespace BK9

/-- The Borodin–Kostochka conjecture. -/
theorem borodin_kostochka (k : ℕ) (hk : 9 ≤ k)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ k) (hfree : G.CliqueFree k) : G.Colorable (k - 1) :=
  Bridge.all_of_nine (fun V _ _ G _ hd hf => borodin_kostochka_nine V G hd hf) k hk V G hdeg hfree

/-- In terms of the maximum degree and the chromatic number: if the maximum degree is at least 9
and the chromatic number is at least the maximum degree, there is a clique on that many vertices. -/
theorem clique_of_chromaticNumber_ge_maxDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 9 ≤ G.maxDegree)
    (hχ : (G.maxDegree : ℕ∞) ≤ G.chromaticNumber) : ∃ s, G.IsNClique G.maxDegree s := by
  by_contra h
  have free : G.CliqueFree G.maxDegree := fun s hs => h ⟨s, hs⟩
  have col := borodin_kostochka G.maxDegree hΔ V G (fun v => G.degree_le_maxDegree v) free
  have bound := col.chromaticNumber_le
  have h2 : G.maxDegree ≤ G.maxDegree - 1 := by exact_mod_cast hχ.trans bound
  omega

/-- The same conclusion from the hitting lemma as a hypothesis (kept for reference). -/
theorem borodin_kostochka_of_hitting (hit : ∀ k, 9 ≤ k → Bridge.Hitting k) (k : ℕ) (hk : 9 ≤ k)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ k) (hfree : G.CliqueFree k) : G.Colorable (k - 1) :=
  Bridge.bridge' borodin_kostochka_nine hit k hk V G hdeg hfree

end BK9
