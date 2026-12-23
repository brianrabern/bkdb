# The sharp 5/6 independence bound

For every integer $g\ge1$ and every finite simple graph $G$,

$$
D\ge6g+3,\quad\Delta(G)\le D,\quad\omega(G)\le D-g
\quad\Longrightarrow\quad |V(G)|\le(D-g)\alpha(G).
$$

Equivalently, for $D\ge9$ and $\Delta(G)\le D$,

$$ |V(G)|\le\max\{\omega(G),\lceil(5D+3)/6\rceil\}\alpha(G). $$

[Proof and consequences](../../docs/BK_CONSEQUENCES.md#2-the-sharp-56-independence-bound) · [Lean statements](Independence.lean) · [Audit](Audit.lean) · [Verification script](verify.sh)

The theorems `BK9.sharp_independence_gap` and `BK9.independence_clique_degree`
use Mathlib's independence number. `BK9.independence_gap_finite` works on
any finite vertex type without decidability assumptions.
`BK9.independence_bound_gap` gives a witnessing independent set.

The threshold is best possible for each gap. The clique $K_{D-g}$ gives
equality, and $C_5[K_{2g+1}]$ violates the inequality at $D=6g+2$.
For $g=1$ this recovers the [original manuscript](sharp-independence.tex)
and its degree-eight counterexample on 15 vertices.

## Proof guide

| Step | Lean source | What it establishes |
|---|---|---|
| Representatives | [Transversal](BK9/Transversal.lean), [Partial](BK9/Partial.lean) | Failure with zero or one omission forces a small dominating set. |
| Large cliques | [BigCliques](BK9/BigCliques.lean) | The extension estimate counts both clique size and available representatives. |
| Private sets | [Exchange](BK9/Exchange.lean) | Partial transversals control exchanges that preserve maximum size. |
| Local count | [Charge](BK9/Charge.lean) | Neighbours in selected cliques account for the excess size of each private set. |
| Global count | [IndependenceBound](BK9/IndependenceBound.lean) | The disjoint private sets would require more charge than all selected cliques can supply. |
| Statement and sharpness | [Independence](Independence.lean) | Both forms of the theorem, equality and failure one degree lower. |

The proof adapts the project's second independence manuscript and its Lean formalization. The bound concerns unweighted independent sets. The [ordinary BK proof](../bk9-core/README.md) is independent of this package.

## Reproduce the checks

This package builds independently. With Git, Bash and elan available, run these commands in this directory.

~~~sh
lake exe cache get
bash verify.sh
~~~

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and records its dependencies. The script builds the source, audits the public declarations and exports the proof terms for replay by the Lean kernel, Lean4Lean and Nanoda. Nanoda permits only `propext`, `Classical.choice` and `Quot.sound`.

The export includes `BK9.gap_equality` and `BK9.gap_obstruction` for all gaps, and the earlier gap-one results.

Build the manuscript with `tectonic sharp-independence.tex` or run `pdflatex sharp-independence.tex` twice. The replays check the Lean terms. The prose is a separate exposition.
