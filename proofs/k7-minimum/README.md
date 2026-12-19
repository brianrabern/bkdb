# Seven-cliques in minimum counterexamples at degree nine

**Theorem.** Suppose that a finite simple graph has maximum degree at most nine, has no nine-clique and admits no proper eight-colouring. If it has the fewest vertices among all such graphs, then it contains a seven-clique.

The minimum ranges over all counterexamples to Borodin–Kostochka at degree nine (BK9). In particular, the comparison includes smaller graphs with seven- or eight-cliques. No condition on the number of edges is needed. The result leaves the arbitrary-order K₇-free statement open. It also leaves **both** clique numbers seven and eight possible for a global minimum.

## Read the result

The [manuscript](seven-cliques.tex) develops the reduction and the auxiliary five-colour argument. It identifies the Lean lemmas used for the detailed case analyses. Build it with `tectonic seven-cliques.tex` or two passes of `pdflatex seven-cliques.tex`. The bibliography is embedded. The [main module](Seven.lean) assembles the proof. The [audit](Audit.lean) restates the result with fully qualified Mathlib names and checks the implication from the two remaining exclusions.

```lean
import Seven

#check BK9.Reverse.seven_of_minimum_order
#check BK9.Reverse.seven_of_minimum_order_finite
#check BK9.Reverse.minimum_cases
#check BK9.Reverse.obstruction
#check BK9.Reverse.remaining
```

* `seven_of_minimum_order` spells out the graph hypotheses, including the quantifier over smaller graphs.
* `seven_of_minimum_order_finite` gives the same result on any finite vertex type without decidability assumptions. It measures degrees by counting neighbours.
* `minimum_cases` gives a K₇ and no K₈, or a K₈ and no K₉.
* `obstruction` obtains a global minimum containing a K₇ from failure of BK9.
* `remaining` proves `BK9.Statement ↔ Excludes 7 ∧ Excludes 8`. Here [`Excludes k`](Seven/Minimum.lean) rules out a global minimum with largest clique of size k. The two exclusions remain hypotheses in the last example of the audit.

## Reproduce the checks

This directory can be copied and built independently. Use Bash, Git and elan with `lean` and `lake` on the path. The [toolchain](lean-toolchain) specifies Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and records its dependencies. Run inside this directory.

```sh
lake exe cache get
bash verify.sh
```

The first command downloads the dependencies and Mathlib cache on a fresh machine. The [verification script](verify.sh) builds the local sources, runs the type and axiom audit, exports the principal theorems and their transitive dependencies into a temporary directory, and replays them through the Lean kernel, Lean4Lean and Nanoda. Nanoda rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. Success ends with `All three proof replays passed.` For a build alone use `lake build`. To repeat the audit after a build use `lake env lean Audit.lean`.

## Proof map

| Argument | Local sources | Key declarations |
|---|---|---|
| Smaller graphs, splits and density | [Children](Seven/Children.lean), [Minimum](Seven/Minimum.lean), [Overlap](Seven/Overlap.lean) | `Minimum.childMinimal`, `Minimum.overlap`, `Marks.sparse` |
| Choosing replacements | [SixClique](Seven/SixClique.lean), [Kernel](Seven/Kernel.lean), [Exchanges](Seven/Exchanges.lean) | `Whole.moves`, `Kernel.miss_marks`, `Best.moves`, `Marked.release` |
| Four-cliques and persistent triangle supports | [Witnesses](Seven/Witnesses.lean), [Support](Seven/Support.lean), [States](Seven/States.lean) | `Active.shrinks`, `Label.return_original`, `Play.enter` |
| Shortest entrances and the final shape | [Entrances](Seven/Entrances.lean), [Reduction](Seven/Reduction.lean) | `Play.paths`, `Last.shape`, `minimum_seven_of_nested` |
| Five-colour induction and smaller families | [FiveClique](Seven/FiveClique.lean), [Contact](Seven/Contact.lean), [Identification](Seven/Identification.lean) | `nested_of_five`, `no_five`, `Fork.impossible` |
| Independent sets, paths and the two-colour splits | [Selection](Seven/Selection.lean), [Weights](Seven/Weights.lean), [Transfer](Seven/Transfer.lean) | `trade_cl3`, `Base.Plan.tight`, `Base.Plan.guide` |
| First return and assembly | [Return](Seven/Return.lean), [Seven](Seven.lean) | `BK9.Branch.five`, `BK9.Reverse.seven_of_minimum_order` |

## Source history and scope

This package adapts the minimum-order and five-colour proofs from the 19 December 2026 verified baseline of borodin-proof-v4 (B reverse-006 and nested-013). The graph proof uses support minimisation and shortest entrances. It does not require the separate independent-transversal lemma. The existence proof here minimises the number of vertices directly. The auxiliary hypergraphs have distinct edges of size at least two.

The [BK9 module](BK9.lean) and [its sources](BK9/) are a frozen copy of the K₆ proof from bkdb commit `d1380a2`. It supplies the five-colour matching theorem used in [Kernel](Seven/Kernel.lean) and the colouring, return and identification lemmas needed throughout. No sibling project, prebuilt local proof or database is required. The formal checks cover the Lean statements and dependencies. The written exposition and any claim of priority require separate review.
