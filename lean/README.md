# Lean

**Status on 19 December 2026: `BK/Lemma6a.lean` has NOT been compiled.** No Lean toolchain was available where it
was written (the release host was not reachable, and building Lean from source was not permitted). Until someone
runs the command below and it ends without an error, the file is a draft: do not cite it as checked.

    lean lean/BK/Lemma6a.lean        # any recent Lean 4; core only, no Mathlib, no lake project needed

It was written against Lean 4.37.1 (core). When it compiles, change this paragraph and the claim
`lemma6a-colouring` in `claims.json`.

## What the file contains

| Theorem | Statement |
| --- | --- |
| `BK.extend_colouring` | a proper colouring of a vertex set P extends to P + u when u is not adjacent to x3, {x1, x2, x3} is a triangle and a whole component of P, and u has at most two neighbours in P outside it |
| `BK.assemble` | proper colourings of three sets that cover V, with disjoint colour sets, glue to a proper colouring of the graph |
| `BK.lemma_6a` | Lemma 6(a): with those hypotheses for the part P0 of a partition of G − u, if G has no proper colouring with the colours C0 ⊕ C1 ⊕ C2 then u is adjacent to x3 |

The proof is simpler than the one in `research/swap/hist/K2X.md` §9(f): the triangle keeps its colours, u takes
the colour of x3, and everywhere else in P one pair of colours is exchanged. Components of P outside the triangle
play no role, and the number of colours is arbitrary.

## What has been machine-checked

`lemma6a_z3.py` (Z3 5.5.0, log `lemma6a_z3.log`): the three statements above, with the same recolouring, as SMT
queries over uninterpreted sorts; each is `unsat`, the hypotheses are satisfiable, and dropping "u not adjacent to
x3" makes the query satisfiable. This checks the mathematics with an SMT solver. It does not check the Lean text.

## What a Lean verification of χ = Δ = 9 ⇒ K6 would need

Nothing below exists. Listed so that nobody mistakes one lemma for the theorem.

1. The statement, in Konigsberg with Mathlib's `SimpleGraph` (milestone M2).
2. The static lemmas for a size-maximum, σ-minimum (3,3,2) partition: Cranston–Rabern Lemmas 4, 5, 6. Lemma 6(a) is
   the file above; Lemma 4 is the hard one (exchange along shortest paths).
3. The move sequence: moves keep the potential, each vertex moves once, clubs, activations, the start convention,
   the rules and that they can be followed together.
4. Proposition L9 (3-part clubs) and Theorem T′ (path clubs): hand arguments of several pages each.
5. The K2-club step. It is a computation over 189 cases with hand case splits. In Lean it needs either a proof by
   hand of every case, or the reduction to the constraint models proved correct in Lean plus a checked certificate
   of infeasibility for each model (the present solver, CP-SAT, gives none).

A realistic order: 1, then 2 (weeks), and for 5 first an independent re-implementation with proof logging, since
that is where an error is most likely and cheapest to find.
