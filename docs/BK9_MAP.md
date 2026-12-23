# A map of the Lean proof of BK9, for simplifying it

22 December 2026, 15:10 PST. Subject: `proofs/bk9` at commit `1428277` (author: Chris). This page records
(1) our independent check, (2) what the final theorem actually depends on, measured by machine, and (3) where
a shorter proof could come from. Items in (3) are proposals, not results.

## 1. Check

Konigsberg `6f2afff`, workflow "check external BK9 proof (full statement)", run 51186527803: the commit was
fetched by hash on a clean runner; `lake build` succeeded (8,156 jobs, 7 minutes); no `sorry`, `axiom` or
`native_decide` in the sources; the package's audit and our own restatement both report only `propext`,
`Classical.choice`, `Quot.sound`. Our restatement writes the degree bound with core `Nat.le` and raw numerals:

    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, Nat.le (G.degree v) 9) → G.CliqueFree 9 → G.Colorable 8

Under the rule of 20 December this is a proof of the conjecture at maximum degree nine. Not done by us: the
package's `verify.sh` (three external replays). The general conjecture for larger maximum degree follows from
this case by a reduction in the literature, which is not in Lean here.

## 2. What the final theorem uses (computed)

Method: a Lean script on the built package collects every constant reachable from
`BK9.borodin_kostochka_nine` and prints the dependency graph of the visible project declarations
(Konigsberg workflow "analyse external BK9 proof", runs 51189642096 and 51191720636). The graph is
`research/bk9-map/graph.txt`; `research/bk9-map/analyse_graph.py` computes the figures below.

* The package has 708 modules, 84,678 lines, and 5,623 named theorems. **The final theorem uses 4,097 of them.**
* **112 modules (20,174 lines) contribute nothing**: all of `Branch`, and all but a few helper lemmas of
  `Hyper`, `Reverse` and `K6Free`. These are the earlier packages for the K6-free case and for the 7-clique.
  **The proof does not use the K6-free theorem, the 7-clique theorem, or any split on the largest clique.**
  From those packages it uses 11 small lemmas (the fields of `Minimum`, `clique_deg`, `clique_sdr`, …).
* Counting unused theorems inside used modules as well, roughly 29% of the lines are dead weight.

Bottlenecks. "Carries" = number of theorems used only through this one; "cone" = number of theorems it depends on.

| Theorem | What it says | Carries | Cone |
|---|---|---|---|
| `Partition.Joint.witness_ore` | every critical witness on the chosen side is 5-Ore (manuscript XII) | 887 | 2,597 |
| `Static.impossible` | the static configuration cannot occur (IX–XI) | 475 | 951 |
| `Slots.MovingFamily.impossible` | the final contradiction (XV) | 477 | 1,041 |
| `MovingSystem.display_inputs` | constraints at protected triangles (XIV) | 382 | 3,228 |
| `Direct.Geometry.tests` | local tests for the displays | 291 | 900 |
| `Histories.compelled_exists` / `joint_exists` | choice of side and reference state (VII–VIII) | 180 | 1,495 |
| `CriticalOn.density_bound` | Kostochka–Yancey for 5-critical graphs, with the non-Ore case (III §4) | 136 | 301 |
| `Partition.filled_exists` | a least-cost partition with no holes (IV–VI) | — | 1,080 |

`CriticalOn.density_bound : CriticalOn G S → FiveOreOn G S ∨ potential G S ≤ 2` is a Lean proof of the
Kostochka–Yancey bound at k = 5 including the refined bound for graphs that are not 5-Ore. That is of
independent interest.

## 3. Where a shorter proof could come from (proposals)

Stage 0, mechanical. Remove the 112 unused modules and the roughly 1,500 unused theorems, rebuild, re-audit.
Expected size about 60,000 lines. No mathematics involved.

Stage 1, separate the library from the argument. Kostochka–Yancey at k = 5 (301 theorems), the Gallai-forest
and list-colouring lemmas, Hall and matchings are classical. A Book proof cites them. What is left is the
argument proper.

Stage 2, the three heavy parts, each with the tool we would try first.

1. **"Every witness is 5-Ore" and the static theorem** (about 1,400 theorems carried between them). In
   the plain least-edges division of §47 of `TOWARD_BK9.md`, the clique lemma (Lean: `BK9.Cut.cross_adj`) makes
   the degree-5 vertices of a witness pairwise adjacent, and then only three witnesses exist: K5, C5[K2]
   minus a vertex, and one graph on 10 vertices (§47(d); a search-free proof is in `docs/CLIQUE_HIGHS.md`).
   Question to settle first: which facts about its partition does the proof use after `witness_ore`? If they
   hold in a least-edges division, this whole block is replaced by one lemma. The known price is that a
   least-edges division can have several bad components, where the present proof arranges one side.
2. **Existence of the partition and choice of side** (IV–VIII). The objective of Rabern's partition theorem
   (arXiv 1202.5855, Theorem 2.1) gives own-degree bounds in one line (Lean: `BK9.Cut.own_le`). The cost with
   holes and counted clique trees does the same job with much more machinery. The "gap" formulation of
   `docs/GAP_TWO.md` is a second candidate.
3. **Local lemmas of I–III** (one missing member, independent tips, the triangle bound). These are instances
   of Cranston–Rabern's classification of d1-choosable joins (arXiv 1203.5380). One uniform list-colouring
   lemma could replace the separate arguments.

Stage 3, find the step that uses 9. By the uniformity test (§34) the proof must contain a step that fails at
maximum degree 8, where C5[K3] is a counterexample. In our frames that step is "two blocks that block each
other" (§48(d)). Locating it in the Lean proof tells us what the proof is really about.

None of Stage 2 or 3 has been started. The first concrete job is the question in item 1.

## 4. Results since (22 December, 17:05 PST)

* **Stage 0 is done.** `proofs/bk9-core` is a pruned copy: 607 Lean files and 62,036 lines instead of 710
  and 84,768 (27% fewer lines; theorem declarations 4,353 to 3,152). It builds and its audit reports only the
  standard axioms (Konigsberg run 51213166382 on bkdb `c20db52`). No proof was changed. The first attempt
  failed in one module because local notation had been deleted; the rule was fixed and the second attempt
  passed.
* Counting standalone declarations only (structure fields excluded): 4,386 theorems, of which the final
  statements need 3,181.
* **Proposal 1 of section 3 is withdrawn as stated.** After "every witness is 5-Ore" the proof still uses
  nearly all of its exchange system, so the least-edges division cannot simply be swapped in. See
  `BK9_SKELETON.md`, which gives the proof in nine lines and names the graph-theoretic theorem of line 7 as
  the first target for a shorter proof.

## 5. Lines of Lean per line of the skeleton (computed, `research/bk9-map/weights.py`)

Each needed declaration is counted in the first block whose interface theorem depends on it.

| Skeleton line | Lines of Lean | Theorems |
|---|---|---|
| 3. Kostochka–Yancey and critical graphs | 4,022 | 250 |
| 2, 4. Local facts and the filled partition | 12,012 | 644 |
| 5, 6. One side stuck; reference state; the count | 3,665 | 308 |
| 7a. The graph-theoretic theorem | 7,810 | 536 |
| 7b. Every witness is 5-Ore, low splits | 7,529 | 545 |
| 8. The matching | 2,957 | 254 |
| 9a. Inputs of the end | 4,773 | 288 |
| 9b. The final assignment and contradiction | 4,972 | 356 |
| Total (declarations only) | 47,740 | 3,181 |

The twelve longest proofs are all local exclusion lemmas, eleven of them in `BK9/MuleLemmas.lean`
(`no_K3_join_six` 344 lines, `no_K3_join_seven` 321, `merge` 218, `no_K9_minus_edge` 212, `eight_clique` 209).
These are results of Cranston and Rabern's paper on minimal counterexamples re-proved for k = 9; see
`LANDON_TRACE.md`.
