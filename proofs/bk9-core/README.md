# bk9-core: the BK9 proof without what the final theorem does not use

This is a pruned copy of `proofs/bk9` (commit `1428277`, by Chris). No proof was changed. It was produced by
`research/bk9-map/prune.py` from a machine-computed dependency graph:

* modules none of whose declarations the three final statements depend on are removed (103 modules);
* in the remaining modules, theorems the final statements do not depend on are deleted;
* definitions are deleted only if their names occur nowhere in the kept text; notation is never deleted.

| | `proofs/bk9` | `proofs/bk9-core` |
|---|---|---|
| Lean files | 710 | 607 |
| lines | 84,768 | 62,036 |
| theorem declarations in the source | 4353 | 3152 |

**Check.** Konigsberg workflow "check the pruned BK9 package (bk9-core)", run 51213166382, on bkdb commit
`c20db52`: `lake build` succeeded (7,950 jobs), and `Audit.lean` reports for `BK9.borodin_kostochka_nine`,
`BK9.borodin_kostochka_nine_finite` and `BK9.nine_clique_of_chromaticNumber` only the axioms `propext`,
`Classical.choice`, `Quot.sound`.

To rebuild: `lake exe cache get && lake build && lake env lean Audit.lean` (Lean and Mathlib versions as in
`lean-toolchain` and `lake-manifest.json`, the same as `proofs/bk9`).

Further simplification is meant to happen here; `proofs/bk9` stays as delivered. See `docs/BK9_MAP.md` and
`docs/BK9_SKELETON.md`.

## Added here: every maximum degree at least nine

`Bridge.lean`, `Transversal.lean`, `Hitting.lean` (Mathlib only) and `AllDegrees.lean` prove

    theorem BK9.borodin_kostochka (k : ℕ) (hk : 9 ≤ k) … (hdeg : ∀ v, G.degree v ≤ k)
        (hfree : G.CliqueFree k) : G.Colorable (k - 1)

with no hypothesis beyond the case k = 9 proved in this package. See `docs/BRIDGE.md`. Checked in Konigsberg
run 51231271713 on bkdb `c8d4eef` (build of both default targets, audit, standard axioms). With these files
the package has 611 Lean files.

## Added here: small cliques of highs

`SmallCliques.lean` (Mathlib only) and `SmallCliquesOre.lean` prove

    theorem BK9.V3.CriticalOn.ore_of_small_high_cliques (h : CriticalOn G S)
        (cap : ∀ v ∈ S, degIn G S v ≤ 5)
        (small : ∀ x ∈ S, degIn G S x = 5 → #{y ∈ S | G.Adj x y ∧ degIn G S y = 5} ≤ 1) :
        FiveOreOn G S

a 5-critical graph of maximum degree 5 in which every vertex of degree 5 has at most one neighbour of degree 5
is 5-Ore. It is not used by the proof of the main theorem; it is a first case of the conjecture in
`docs/HIGH_CLIQUES.md`. Checked in Konigsberg run 51250010134 on bkdb `ad83561` (19,680 jobs, audit, standard
axioms). With these files the package has 613 Lean files.

