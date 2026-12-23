# Borodin–Kostochka proof skeleton

For the second Lean proof, ThreeEdges.book, see the [numbered derivation](../proofs/book/manuscript/skeleton.pdf), the [complete proof](../proofs/book/manuscript/book.pdf) and the [LaTeX sources](../proofs/book/manuscript/README.md).

## Earlier derivation through bk9-core

**23 December 2026.** [Three edges are not enough](../proofs/book/README.md) gives a seven-page route through the endgame using Wang’s partition lemmas. The cut on page 3 works for both Ore and non-Ore witnesses. The argument below records the separate route through the existing Lean development.

22 December 2026. This is the cleanest arrangement we have of the existing proof: one derivation, twelve named
lemmas. It is not yet a shorter proof. Status of every lemma is in the table below. Lean names are in
`proofs/bk9-core`.

**Claim.** For every k ≥ 9 and every finite graph G: if every vertex has at most k neighbours and G has no
k-clique, then G has a proper colouring with k − 1 colours.

**Proof.**

*Part I: k = 9.*

1. Assume not: some finite graph has all degrees at most 9, no 9-clique, and no 8-colouring. (Assumption)
2. Let G be such a graph with the fewest vertices. Every proper induced subgraph of G is 8-colourable. (From 1)
3. G has the local properties of Lemma A. (Lemma A, from 2)
4. V(G) splits into two sides B and H, neither containing a 5-clique, of least cost. (Lemma B, from 3)
   - 4.1 A *witness* is a subgraph of a side that is not 4-colourable and is minimal with that property.
     It is 5-critical and has maximum degree 5.
   - 4.2 A vertex of degree 5 in a witness (a *high*) has exactly five neighbours on its side and four on
     the other, and those four form a clique.
5. In every partition reachable from this one by cost-preserving exchanges, the side H has a witness, for a
   suitable choice of which side to call H. (Lemma C)
   - 5.1 Suppose each side could reach a 4-colourable state.
   - 5.2 Exchanges begun on opposite sides commute, so one partition has both sides 4-colourable.
   - 5.3 Then G is 8-colourable, contradicting 1.
6. Fix a reachable partition as in Lemma D and a witness M on H. (From 5)
7. In M, twice (lows − highs) equals a sum of charges, each at least 0: the highs fall into disjoint cliques,
   a high in a clique of size s pays 4 − s, and a low seeing r highs from outside pays 2 − r. (Lemma D)
8. M is 5-Ore.
   - 8.1 Suppose not.
   - 8.2 Then lows − highs ≤ 2. (Lemma E)
   - 8.3 No 5-critical graph of maximum degree 5 has the structure of line 7 with total charge at most 4.
     (Lemma F) Contradiction.
9. M arises from K5 by repeatedly splitting a low into two non-adjacent highs with a common triangle of lows.
   M is not K5, by 4. So M has a *terminal pair*: two non-adjacent highs with a common low triangle.
   (Lemma G, from 8)
10. Over all reachable partitions, every vertex that can change sides lies in at most one terminal pair.
    (Lemma H)
11. Reserve candidates to exclude marks on terminal triangles. Orient the remaining pairs twice and
    exchange moving highs for cheaper vacant candidates until the weight stops decreasing. At this
    state the witness, after the protected contractions, has 5 or 9 vertices. (Lemma I, from 10 and
    the local geometry, [two-pass proof](TWO_PASSES.md))
12. An unmarked five would be K5. Exclude marked fives and both kinds of nine by the display and
    exchange tests at the same state. (Lemma J) This contradicts 5.
13. So no graph as in 1 exists. (1–12)

*Part II: from k to k + 1, for k ≥ 9.*

14. Let all degrees of G be at most k + 1, and let G have no (k + 1)-clique.
15. Some independent set I meets every k-clique of G. (Lemma K)
    - 15.1 A vertex of a k-clique has at most two neighbours outside it.
    - 15.2 Take a largest family F of pairwise disjoint k-cliques. Every k-clique meets a member of F.
    - 15.3 For D in F, at most two vertices outside D lie in k-cliques meeting D. The vertices of D adjacent
      to them form the *core* of D, which lies in every k-clique meeting D.
    - 15.4 A core has at least 8 vertices, or its vertices have no neighbours in other members of F.
    - 15.5 Choose one vertex in each core, pairwise non-adjacent. (Lemma T, from 15.1 and 15.4)
16. Enlarge I to a maximal independent set J. In G − J every degree is at most k and there is no k-clique.
17. Colour G − J with k − 1 colours by the case k, and J with one more colour. ∎

## The lemmas

| | Statement in one line | Source of the idea | Lean | Short proof known? |
|---|---|---|---|---|
| A | In G: a vertex outside an 8-clique sees at most one of its vertices; a triangle has at most five common neighbours; no 6-clique is joined to three independent vertices; and the boundary cases. | Cranston–Rabern, mules and lists of size degree − 1 | yes (`BK9/MuleLemmas`, `Tips…`), long | Not unified. One general list lemma should do it. |
| B | A least-cost partition with no unassigned vertex exists, with 4.1 and 4.2. | Mozhan partitions as in Cranston–Rabern; Rabern's objective | yes (`Partition.filled_exists`), long | No. |
| C | Opposite exchanges commute; one side is stuck. | new | yes (`Histories.compelled_exists`) | The idea is short; the bookkeeping is not. |
| D | The count of line 7 at a doubly maximal reference state. | discharging in Rabern's style; the bound on r is new | yes (`Partition.joint_exists`) | No. |
| E | A 5-critical graph has 9·vertices − 4·edges equal to 5 if it is 5-Ore and at most 2 otherwise. | Kostochka–Yancey | yes (`CriticalOn.density_bound`) | Cited in a Book proof. |
| F | Line 8.3. | extends Kostochka–Rabern–Stiebitz from independent highs to highs in cliques | yes (`Static.impossible`), 7,810 lines | [Candidate paper proof](STATIC_SHORT.md) using colour swaps across a cut. [Seven static graphs](SEVEN_STATIC_GRAPHS.md) remain before the non-Ore assumption. |
| G | A 5-Ore graph of maximum degree 5 with the structure of line 7 comes from K5 by low splits. | Ore compositions; the first split is O5 | yes (`witness_descent`) | [Three paragraphs](STATIC_SHORT.md#lemma-g-in-three-paragraphs) for the graph conclusion, including the protected four-cycle hypothesis. |
| H | Line 10. | new | yes (`partner_unique`) | No. |
| I | Line 11. | new | yes (`display_inputs`, `exists_small`) | [Two orientations](TWO_PASSES.md) replace the Hall assignment. Standalone Lean check of the orientation and local count. |
| J | Line 12. | the graphs are those of Kostochka–Rabern–Stiebitz | yes (`MovingFamily.no_solution`) | No. |
| K | Line 15. | Rabern, J. Graph Theory 2011 (after Kostochka) | yes (`Hit.hitting`), 421 lines | Yes: lines 15.1 to 15.5. |
| T | If every element has at most two conflicts and every part has at least 8 elements, one element can be chosen from each part without conflicts. | ours; replaces Haxell's theorem | yes (`Transversal.independent_transversal`), 358 lines | Yes: three matchings, then halve three times (`BRIDGE.md` §4). |

Lines 16 and 17 are in Lean (`Bridge.step`).

## What separates this from a proof from the Book

1. ~~Lemma K in Lean.~~ Done on 22 December: the claim is now proved in Lean for every k ≥ 9 (`BK9.borodin_kostochka`).
2. Lemma A from one list-colouring lemma.
3. [The static argument](STATIC_SHORT.md) covers F and the graph part of G on paper. Passing from
   the partition witness to the static hypotheses still needs the protected-label argument.
   A cleaner statement that would replace F, without the bound on r, is conjectured in
   `HIGH_CLIQUES.md` and checked by exhaustive search for at most six highs. It is reduced there to
   3-connected graphs (argued) and proved in Lean when the cliques of highs have at most two vertices
   (`CriticalOn.ore_of_small_high_cliques`).
4. Lemmas A to D and H to J are where the length is (about 28,400 of 47,740 lines; F and G take another 15,300). The skeleton is short
   because their statements are short; their proofs are not. A Book proof needs a shorter geometric explanation of partner uniqueness and the last
   marked and unmarked cases. The two-pass argument removes Hall from the assignment, retaining Lemma H.
