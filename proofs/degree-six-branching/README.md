# Branching among the vertices of degree six

**Conditional Lean theorem.** Assuming the non-Ore density bound at degree six in [Kostochka and Yancey, Theorem 6](https://arxiv.org/pdf/1408.0846#page=3), every finite simple graph of maximum degree at most six with no $K_6$ and no five-colouring has a vertex of degree six with at least three neighbours of degree six.

**Scope of verification.** The published bound is an explicit parameter `BranchSix.KostochkaYanceySix V` of `BranchSix.degreeSixBranching_of_KY`. This package proves the reduction, the exclusion of Ore compositions, and the recolouring argument. It leaves the published density inequality as an input.

[Manuscript](degree-six-branching.tex) · [Public theorem](SixBranch.lean) · [Audit](Audit.lean) · [Verification script](verify.sh)

## Proof guide

| Step | Lean source | Argument |
|---|---|---|
| Colouring tools | [BranchBasics](SixBranch/BranchBasics.lean) | Greedy extension, connectivity and degree sums |
| Low vertices | [BranchCycle](SixBranch/BranchCycle.lean) | The low critical cycle forces two disjoint triangles among high vertices. |
| Recolouring | [BranchPaint](SixBranch/BranchPaint.lean) | A fourth colour on one high vertex gives a compatible colouring of the low vertices. |
| Density and criticality | [Branching](SixBranch/Branching.lean) | Extract a critical subgraph, bound low edges and lift the resulting branch. |
| Ore compositions | [SixBranch](SixBranch.lean) | Define the recursive construction and exclude it via a degree sum of at least 13. |

The argument sharpens the count from round 10. Once the two high triangles have been found, at most four low edges remain in total. At most one lies off the cycle. One of the six high vertices can share the fourth colour with a designated endpoint of that edge.

## Reproduce the checks

This package builds independently. With Git, Bash and elan available, run these commands in this directory.

~~~sh
lake exe cache get
bash verify.sh
~~~

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and records its dependencies. The script builds the source, audits the public declarations and exports the proof terms for replay by the Lean kernel, Lean4Lean and Nanoda. Nanoda permits only `propext`, `Classical.choice` and `Quot.sound`.

`BranchSix.branchingOfDensity` takes the numerical bound on one critical set directly. `BranchSix.notOre` proves the Ore exclusion independently of the density result. The axiom check leaves every theorem parameter visible in its type.

Build the manuscript with `tectonic degree-six-branching.tex` or run `pdflatex degree-six-branching.tex` twice. The replays check the Lean terms. The prose is a separate exposition.
