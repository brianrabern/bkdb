# Counting critical induced subgraphs under a degree bound

**Theorem.** Let $G$ be a vertex-critical $k$-chromatic graph on $n$ vertices, with $k\geq6$ and maximum degree at most $k$. Let $m$ count the distinct vertex sets inducing vertex-critical $(k-1)$-chromatic subgraphs. Then

$$ (k-4)n \leq 3(3k-1)((k-4)+k(k-2))m. $$

At $k=9$ this reads $5n\leq5304m$. Overlapping vertex sets count separately, and eight-cliques count towards the total. The same bound holds for any family of these sets for which no independent set meets every member.

[Manuscript](linear-critical-count.tex) · [Public theorem](CriticalCount.lean) · [Audit](Audit.lean) · [Verification script](verify.sh)

## Proof guide

| Part | Lean source | Argument |
|---|---|---|
| Low vertices | [Low](CriticalCount/Low.lean) | Remove end blocks in a Gallai forest and bound the edges leaving a subset of low vertices. |
| Choosing a batch | [Batch](CriticalCount/Batch.lean) | Transversal domination gives a group of members whose available vertices have small union. |
| Boundary | [Boundary](CriticalCount/Boundary.lean) | Charge the change in the edge boundary when a member joins the union. |
| Counting | [CriticalCount](CriticalCount.lean) | Maximize the covered family subject to the accumulated bound, then show that its union is the whole graph. |

In [Basic](BK9/Basic.lean), `Crit G d H` means that the induced graph on H fails to admit d colours and deleting any one vertex restores d-colourability. The host parameter is k−1 and the members use k−2. A single extra colour suffices to restore a deleted vertex.

The argument comes from round 61. It imposes a maximum-degree bound and leaves both clique numbers open for BK9.

## Reproduce the checks

This package builds independently. With Git, Bash and elan available, run these commands in this directory.

~~~sh
lake exe cache get
bash verify.sh
~~~

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and records its dependencies. The script builds the source, audits the public declarations and exports the proof terms for replay by the Lean kernel, Lean4Lean and Nanoda. Nanoda permits only `propext`, `Classical.choice` and `Quot.sound`.

`BK9.Linear.count_family` is the family theorem. `linear_count` proves that the full family qualifies, and `linear_count_nine` specializes the coefficient to nine.

Build the manuscript with `tectonic linear-critical-count.tex` or run `pdflatex linear-critical-count.tex` twice. The replays check the Lean terms. The prose is a separate exposition.
