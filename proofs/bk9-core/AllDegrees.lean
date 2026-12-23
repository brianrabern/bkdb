import BorodinKostochka
import Bridge

/-!
# Borodin–Kostochka at every maximum degree at least nine, given the hitting lemma

`BK9.borodin_kostochka_nine` is the case of maximum degree nine.  `BK9.Bridge.bridge'` lifts it to
every maximum degree `k ≥ 9`, provided that for every `k ≥ 9` a graph with all degrees at most
`k + 1` and no `(k + 1)`-clique has an independent set meeting every `k`-clique
(`BK9.Bridge.Hitting k`; a special case of Rabern's hitting lemma, J. Graph Theory 66 (2011) 32–37).
The hitting lemma is a hypothesis of the theorem below; it is not proved in Lean here.
-/

namespace BK9

/-- If the hitting lemma holds, every finite graph with all degrees at most `k`, where `k ≥ 9`,
and no `k`-clique has a proper colouring with `k - 1` colours. -/
theorem borodin_kostochka_of_hitting (hit : ∀ k, 9 ≤ k → Bridge.Hitting k) (k : ℕ) (hk : 9 ≤ k)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ k) (hfree : G.CliqueFree k) : G.Colorable (k - 1) :=
  Bridge.bridge' borodin_kostochka_nine hit k hk V G hdeg hfree

end BK9
