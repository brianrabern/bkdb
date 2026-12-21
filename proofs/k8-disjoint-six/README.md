# A six-clique outside each eight-clique at minimum order

**Theorem.** In every globally smallest counterexample to Borodin–Kostochka at degree nine, each eight-clique has a vertex-disjoint six-clique. Edges between the two cliques are allowed.

The minimum ranges over all smaller graphs with the same degree and clique restrictions. No maximum-edge condition is imposed. Different eight-cliques may use the same witness.

[Manuscript](k8-disjoint-six.tex) · [Public theorem](DisjointSix.lean) · [Audit](Audit.lean) · [Verification script](verify.sh)

## Proof guide

| Step | Source | Key declarations |
|---|---|---|
| Exterior exchanges | [Exterior](DisjointSix/Exterior.lean), [Reference](DisjointSix/Reference.lean) | `Law.pass`, `Opt.sparse` |
| Convert the omitted vertex into a deletion problem | [Contacts](DisjointSix/Contacts.lean) | `Opt.project`, `disjoint_of_inner` |
| Select a fifth colour and keep the row constraints | [RowSelection](DisjointSix/RowSelection.lean), [RowReduction](DisjointSix/RowReduction.lean) | `select`, `five`, `inner_of_four` |
| Control nested paths and classify endpoints | [NestedPaths](DisjointSix/NestedPaths.lean), [LastReturn](DisjointSix/LastReturn.lean), [Assembly](DisjointSix/Assembly.lean) | `Stressed.grow`, `four_of_positions`, `classify` |
| Apply three successive choices of reference | [Exterior](DisjointSix/Exterior.lean), [Assembly](DisjointSix/Assembly.lean) | `disjoint_of_parts`, `Moon.disjoint_six` |

The source sections retain the names used in the original proof of the disjoint-clique result. The manuscript explains the reduction and identifies the formal proofs of the case analyses.

## Reproduce the checks

This package builds independently. With Git, Bash and elan available, run these commands in this directory.

~~~sh
lake exe cache get
bash verify.sh
~~~

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and records its dependencies. The script builds the source, audits the public declarations and exports the proof terms for replay by the Lean kernel, Lean4Lean and Nanoda. Nanoda permits only `propext`, `Classical.choice` and `Quot.sound`.

`BK9.disjoint_six_of_minimum_order` expands all graph hypotheses and `Moon.disjoint_six` uses the equivalent `Minimum` structure. Both are exported.

Build the manuscript with `tectonic k8-disjoint-six.tex` or run `pdflatex k8-disjoint-six.tex` twice. The replays check the Lean terms. The prose is a separate exposition.
