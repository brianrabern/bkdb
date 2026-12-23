# Three edges are not enough

[Seven-page proof note](three-edges.pdf) · [LaTeX](three-edges.tex) · [Standalone Lean checks](ThreeEdges.lean)

This is a shortened endgame for Borodin–Kostochka using the partition
lemmas of [Hongyang Wang, arXiv:2612.33470v1](https://arxiv.org/abs/2612.33470v1).
The theorem in the note covers every integer k ≥ 9. The note cites
the partition results through Lemma 7.6, including the matching in
Theorem 5.5. It uses the spare choices of §8.3 and the first count of
Lemma 8.2, and cites [Kostochka–Yancey, Theorem 6](https://arxiv.org/pdf/1408.0846#page=3).
It does not invoke Wang’s final conclusion.

## The shortcut

* **Pages 2–3.** Work in a sink component of the allowed moves.
  At the first return, the old vertices shared with the returning
  witness have a small edge boundary. This settles the Ore case using
  the terminal move and the shape list. See also the earlier
  [Ore cut note](../../docs/WANG_CUT.md).
* **Pages 4–5.** A spare that excludes a low vertex also excludes
  every fixed neighbour of that vertex. Record distinct edges to these
  absent vertices by arrows between spare places. If two highs choose
  equal or adjacent lows, one exchange can move the first vertex
  of a shorter path to the front of a longer one, or create a loop.
  The extremal diagram separates the choices. No history of charges
  or separation along arbitrary paths of lows is needed.
* **Page 6.** Stop the density count as soon as every low is covered.
  Every covered low is fixed. A suppressed four would have produced
  two releasable lows, so there were no suppressions. A move now
  excludes two of the departing high's five neighbours. At most three
  edges can cross the cut at first return. Every 5-critical graph
  needs at least four.
* **Page 7.** The independent-set inequality and the induction on k.

The repository's [complete formal proof](../bk9-core/) uses another
partition argument. The proof note makes no claim that the new
endgame can be substituted directly into that Lean development.

## What Lean checks

From the repository root, with Lean 4.31.0 and no Mathlib dependency, run

    lean +v4.31.0 proofs/book/ThreeEdges.lean

* `ThreeEdges.separation` constructs an admissible diagram in which
  no two path starts can both overwrite towards one another, including
  the case of one start used twice. The vertex list enumerates the
  spare places after the number of domains has been maximized.
  Interpret `valid R` as the existence of a reachable position with
  distinct edge records for R. Interpret `Can valid R a b` as the ability
  to draw a → b while preserving any subset of the arrows with other
  sources. A conflict supplies both directions by the graph argument
  on page 5. The Lean theorem proves the optimization for any such
  predicate and handles empty paths as contributing zero.
* `ThreeEdges.no_uncovered` derives q = 0 from the counting
  inequalities, including the availability of the extra independent
  vertex when H = 3 and b ≤ 2.
* `ThreeEdges.first_return` proves (2) for finite adjacency rows
  from the embeddings and degree bound at the first return.

The proof that Wang's states satisfy these hypotheses, the kernel
argument and the application of criticality are on paper. All three
axiom audits use only a subset of `propext`, `Classical.choice` and
`Quot.sound`. To typeset the note, use pdfLaTeX twice on
`three-edges.tex`.
