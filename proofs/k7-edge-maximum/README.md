# Seven degree-nine vertices in an extremal counterexample

**Theorem.** Suppose a finite simple graph with maximum degree at most nine, no nine-clique and no eight-colouring has the fewest vertices among all such graphs. Among graphs tied for that minimum, take one with the most edges. It contains a seven-clique $Q$ whose vertices all have degree nine. The choice can be made so that at least one of the following holds.

* Some eight-clique contains $Q$.
* Every vertex outside $Q$ has at most three neighbours in $Q$.

The maximum-edge assumption applies to the second optimization. The earlier minimum-order result alone gives a seven-clique without a degree or outside-neighbour guarantee.

[Manuscript](k7-edge-maximum.tex) · [Public theorem](HighSeven.lean) · [Audit](Audit.lean) · [Verification script](verify.sh)

## Proof guide

| Step | Where to read |
|---|---|
| Separate the eight-clique case. At most one vertex of such a clique has degree eight. | [InnerReduction.lean](HighSeven/InnerReduction.lean), `F.eight_high` |
| Use the maximum-edge condition to make the degree-eight vertices a clique. If there is no pure all-high seven-clique and no eight-clique, at most three pure seven-cliques can occur. | [Minimality.lean](HighSeven/Minimality.lean), `Mule.low_adj`, and [Six.lean](HighSeven/Six.lean), `F.pure_limit` |
| Choose a split into a five-colourable set and a set three-colourable after one deletion. Mark traces of six-cliques and preserve their groups along exchanges. | [Pivot.lean](HighSeven/Pivot.lean), [Menus.lean](HighSeven/Menus.lean) and [Rows.lean](HighSeven/Rows.lean) |
| Reduce a failed exchange to paths and labelled triangles among removable vertices. Exclude the resulting five-colour obstruction. | [InnerReduction.lean](HighSeven/InnerReduction.lean), `Projected.stop` and `Cover.alt`, and [Assembly.lean](HighSeven/Assembly.lean), `Willow.impossible` |
| Obtain two disjoint pure seven-cliques, force a third, then force another avoiding one specified vertex in each of the three. | [Triple.lean](HighSeven/Triple.lean), `Triple.force`, and [Assembly.lean](HighSeven/Assembly.lean), `Bough.init`, `Bough.third` and `Bough.alternative` |
| Combine the two cases in the public theorem. | [HighSeven.lean](HighSeven.lean), `BK9.high_seven_of_max_edges` |

## Reproduce the checks

This package builds independently. With Git, Bash and elan available, run these commands in this directory.

~~~sh
lake exe cache get
bash verify.sh
~~~

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and records its dependencies. The script builds the source, audits the public declarations and exports the proof terms for replay by the Lean kernel, Lean4Lean and Nanoda. Nanoda permits only `propext`, `Classical.choice` and `Quot.sound`.

The public theorem `BK9.high_seven_of_max_edges` expands both optimizations. Maximal edge count is compared on the same vertex set, since any graph of the same order can be relabelled on it. The audit also checks `V5.B.Bough.alternative`.

The package groups the V5 exchange argument and its prerequisites by topic. Each source section preserves its earlier module name. It is independent of the other proof packages.

Build the manuscript with `tectonic k7-edge-maximum.tex` or run `pdflatex k7-edge-maximum.tex` twice. The replays check the Lean terms. The prose is a separate exposition.
