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

## Added here: the step to every maximum degree

`Bridge.lean` (Mathlib only) and `AllDegrees.lean` prove `BK9.borodin_kostochka_of_hitting`: the statement
for every maximum degree k ≥ 9, on the hypothesis that an independent set meeting every k-clique exists
(`BK9.Bridge.Hitting k`, a special case of Rabern's hitting lemma, which is not proved in Lean here). Checked
in Konigsberg run 51222243521 on bkdb `0824483` (build of both default targets, audit, standard axioms). See
`docs/BRIDGE.md`. With these two files the package has 609 Lean files and 62,218 lines.
