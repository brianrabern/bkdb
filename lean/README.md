# Lean

**Status on 19 December 2026: the three files in `BK/` compile with no error and no `sorry`** (`check.log`).
Checker: Lean 4, core only (no Mathlib), built here from the source of `leanprover/lean4` at tag v4.37.1; the binary
that checked them is that tree's bootstrap compiler ("stage0", reports version 4.37.0-pre) with the `Init` library
it compiled. The same proofs compile with the official Lean 4.31.0 toolchain as the Konigsberg entry
`Literature/Coloring/CranstonRabern_PartitionColoringLemmas` (that repository's CI on commit `b80874e`, 20 December
2026 UTC: build and live axiom gate green). These files themselves have not been run through an official binary; to do so:

    sh lean/check.sh                 # any recent Lean 4 on PATH; core only, no lake project needed

Axioms used by the theorems: `propext`, `Classical.choice`, `Quot.sound` (the standard three).

## What is checked

| File | Theorem | Statement |
| --- | --- | --- |
| `BK/Lemma6a.lean` | `BK.extend_colouring` | a proper colouring of a vertex set P extends to P + u when u is not adjacent to x3, {x1, x2, x3} is a triangle and a whole component of P, and u has at most two neighbours in P outside it |
| | `BK.assemble` | proper colourings of three sets that cover V, with disjoint colour sets, glue to a proper colouring of the graph |
| | `BK.lemma_6a` | **Lemma 6(a)**: with those hypotheses for the part P0 of a partition of G − u, if G has no proper colouring with the colours C0 ⊕ C1 ⊕ C2 then u is adjacent to x3 |
| `BK/Static.lean` | `BK.extend_two_blocks` | component form of Lemma 5(a), contrapositive: if P splits into two blocks with no edge between them and u has at most two neighbours in each, P + u has a proper colouring (three colours exist) |
| | `BK.extend_le_two`, `BK.extend_le_one` | a vertex with at most 2 (at most 1) neighbours in P can be added, with 3 (2) colours: the degree bounds 3, 3, 2 of the uncoloured vertex |
| `BK/K6Statement.lean` | `BK.K6Statement`, `BK.BK9Statement` | the target statements for graphs on `Fin n`, as definitions. **Not proved.** `BK.k6_of_bk9` (the second implies the first) is a sanity lemma |

These are the colouring facts that need no minimality. The proof of 6(a) is simpler than the one in
`research/swap/hist/K2X.md` §9(f): the triangle keeps its colours, u takes the colour of x3, and everywhere else in
P one pair of colours is exchanged; the number of colours is arbitrary.

`lemma6a_z3.py` (Z3, log `lemma6a_z3.log`) checks the statements of `Lemma6a.lean` a second way, as SMT queries.

## What is NOT checked: everything else

A Lean proof of χ = Δ = 9 ⇒ K6 would need all of this, and none of it exists:

1. The statement in Konigsberg with Mathlib's `SimpleGraph` (milestone M2), and its equivalence with `K6Statement`.
2. The static lemmas for a size-maximum, σ-minimum (3,3,2) partition that DO use minimality: Cranston–Rabern
   Lemma 4 (exchange along shortest paths), F6, the even-path fact for the bipartite part.
3. The move sequence: moves keep the potential, each vertex moves once, clubs, activations, the start convention,
   the rules and that they can be followed together.
4. Proposition L9 (3-part clubs) and Theorem T′ (path clubs): hand arguments of several pages each.
5. The K2-club step: a computation over 189 cases with hand case splits. In Lean it needs either a proof by hand of
   every case, or the reduction to the constraint models proved correct plus a checked certificate of infeasibility
   for each model (the present solver, CP-SAT, gives none).

Steps 2–4 need finite sets and cardinalities, so Mathlib; it could not be fetched here (its cache host is not on
the network allowlist).
