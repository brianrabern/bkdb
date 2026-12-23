# bk9-core: the BK9 proof without what the final theorem does not use

The initial version was a pruned copy of `proofs/bk9` (commit `1428277`, by Chris). The figures below
describe that version. It was produced by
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

## Simplifications shared with the three-edge proof

After the first proof was checked we learned of Wang's preprint and simplified this step
using his [extension count, §2.1](https://arxiv.org/pdf/2612.33470v1). See the
[timeline](../../docs/WANG_MAP.md#timeline). The [current proof](Transversal.lean) deletes one
representative at a time. It replaces the three successive matching arguments in the
higher-degree step. The [kernel bound](Proof/KernelBound.lean) now proves
`e(A,B) < |A| + 2|B|` when A consists of lows and B of highs of degree five, at least
one side is independent and their union is nonempty. This supplies both the original
density proof and the [new count](../book/Count.lean).

The full package and `Audit.lean` passed locally on Lean 4.37.0 after these changes.
`BK9.borodin_kostochka` still uses the original partition argument for nine.
The [second proof](../book/) now proves the full theorem as `ThreeEdges.book`.
The earlier [seven-page note](../book/three-edges.pdf) has a conditional Lean counterpart.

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

## Weighted and fractional gap bounds

[FractionalGap.lean](FractionalGap.lean) proves that the weighted and
fractional versions of the 5/6 independence theorem hold universally
exactly at gap one. [The proof note](../../docs/FRACTIONAL_GAP.md)
gives the counterexamples and their fractional costs. Run `bash verify-gap.sh`
to replay the two negative results independently of BK.

## Added here: consequences, sharpness, and Brooks' theorem

`Consequences.lean` states, for a finite graph G with maximum degree Δ, clique number ω and chromatic number χ:

| Lean name (`BK9.Consequences.`) | Statement |
|---|---|
| `chromaticNumber_le_max` | If Δ ≥ 9 then χ ≤ max{ω, Δ − 1}: the usual form of the conjecture |
| `exists_clique_maxDegree_sub_three` | If χ ≥ Δ ≥ 9 there is a clique on Δ − 3 vertices: Conjecture 1 of Cranston and Rabern, "Graphs with χ = Δ have big cliques", for every Δ ≥ 9 (it was open for Δ = 9, 11, 12; the cases Δ = 6 and 8 remain open) |
| `exists_triangle_joined_to_six` | If χ ≥ Δ = 9 there is a triangle joined to six further vertices: the form Cranston and Rabern proved equivalent to the conjecture |
| `reed_bound` | If Δ ≥ 9 and ω ≥ Δ − 4 then χ ≤ ⌈(ω + Δ + 1)/2⌉: these cases of Reed's conjecture |
| `brooks_and_borodin_kostochka` | For Δ ≥ 9: no clique on Δ + 1 vertices gives Δ colours (Brooks), no clique on Δ vertices gives Δ − 1 |

The first four are derived in `ConsequencesOf.lean` from the statement alone, with Mathlib only.

`Sharp.lean` proves that nine cannot be lowered: `BK9.Sharp.eight_fails` says the statement with 8 in place of 9
is false. The witness is Catlin's graph, a 5-cycle with every vertex replaced by a triangle: 15 vertices, every
degree 8, no clique on 7 vertices, no proper colouring with 7 colours.

`BrooksLean/` is Brooks' theorem (`SimpleGraph.brooks`), copied from
[brianrabern/BrooksLean](https://github.com/brianrabern/BrooksLean); see the note in that folder.

**Check.** Konigsberg workflow "check consequences of BK (full package build)", run 51285295743: the package with
these files built (19,705 jobs) and the audit reports only `propext`, `Classical.choice`, `Quot.sound` for the
five statements above, for `BK9.Sharp.eight_fails` and for `SimpleGraph.brooks`.

## Added here: Lemma 3.4 of Wang's preprint

`Wang/Lemma34.lean` states Lemma 3.4 of Wang's preprint (arXiv:2612.33470v1) in the preprint's terms and
proves it, over a copy of fifteen files of `Proof/Partition` in which the potential is his. See
[`Wang/README.md`](Wang/README.md) and [`docs/WANG_MAP.md`](../../docs/WANG_MAP.md) §6a. Checked before
pushing: Konigsberg workflow "check Wang Lemma 3.4 in Lean", run 51385664583.

