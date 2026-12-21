# A sharp independence bound above degree eight

**Theorem.** For every integer $D\geq9$, a finite simple graph $G$ with $\Delta(G)\leq D$ and no $K_D$ satisfies

$$ |V(G)| \leq (D-1)\,\alpha(G). $$

The complete graph on $D-1$ vertices attains equality. Replacing each vertex of a five-cycle by a triangle, with all edges between consecutive triangles, gives a counterexample at $D=8$. The graph has 15 vertices and independence number two.

[Manuscript](sharp-independence.tex) · [Public theorem](Independence.lean) · [Audit](Audit.lean) · [Verification script](verify.sh)

## Proof guide

| Step | Lean source | What it establishes |
|---|---|---|
| Representatives | [Transversal](BK9/Transversal.lean) | Failure of an independent transversal forces a small dominating set. |
| Large cliques | [BigCliques](BK9/BigCliques.lean) | Large maximal cliques are disjoint in a smallest failure. A failed extension forces a lower bound on contacts. |
| Private sets | [IndependenceBound](BK9/IndependenceBound.lean) | The only large private sets occur at degree nine. Their edge contribution contradicts the final count. |
| Statement and sharpness | [Independence](Independence.lean) | The bound in Mathlib notation, the equality case and failure at degree eight. |

`BK9.independence_bound` gives a witnessing set. `BK9.sharp_independence` uses Mathlib’s `SimpleGraph.indepNum`. The theorem `BK9.independence_finite` needs only a finite vertex type and counts neighbours without decidability assumptions.

The proof adapts the project's second independence manuscript and its Lean formalization. The bound concerns unweighted independent sets. Obtaining an eight-colouring under the BK9 hypotheses remains a separate question.

## Reproduce the checks

This package builds independently. With Git, Bash and elan available, run these commands in this directory.

~~~sh
lake exe cache get
bash verify.sh
~~~

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and records its dependencies. The script builds the source, audits the public declarations and exports the proof terms for replay by the Lean kernel, Lean4Lean and Nanoda. Nanoda permits only `propext`, `Classical.choice` and `Quot.sound`.

The export includes `BK9.equality_example` and `BK9.degree_eight_example`. The finite calculation for the latter is checked in the kernel.

Build the manuscript with `tectonic sharp-independence.tex` or run `pdflatex sharp-independence.tex` twice. The replays check the Lean terms. The prose is a separate exposition.
