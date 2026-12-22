# The proof skeleton for Borodin–Kostochka at maximum degree 9

This page is the single statement of what is proved, what is open, and what counts as progress.
Every line is either justified by the lines it cites, or machine-checked in Lean, or marked **open**.
There are exactly two open lines: 6.4 and 7.4.

## Definitions

- *Graph*: finite, simple, undirected.
- *k-clique*: k pairwise adjacent vertices.
- *k-colouring*: a map from the vertices to k colours such that adjacent vertices get different colours.
- H(G): every vertex of G has at most 9 neighbours, and G has no 9-clique.
- For a set Q of vertices and a colouring c of G − Q: a vertex q of Q *sees* a colour if some neighbour of q
  outside Q has that colour.

Heredity: if H(G) holds and G′ is obtained from G by deleting vertices, then H(G′) holds.

## Claim

For every graph G: if H(G), then G has an 8-colouring.

## Proof

1. Suppose not. Then some graph satisfies H and has no 8-colouring.
2. Choose such a graph G with the least number of vertices. *(least number principle)*
3. So: (a) H(G); (b) G has no 8-colouring; (c) every graph with fewer vertices than G that satisfies H has an
   8-colouring. *(by 2)*
4. G has a 7-clique. *(Lean: `minimum_seven`; uses 3)*
5. G has an 8-clique, or G has no 8-clique.
6. **Case A: G has an 8-clique.** Let Q be one.
   - 6.1 G − Q has an 8-colouring. *(heredity, 3c)*
   - 6.2 Every vertex of Q has at most 2 neighbours outside Q *(3a)*, and every vertex outside Q has at most
     1 neighbour in Q *(Lean: `le_one_of_eight`; uses 3)*.
   - 6.3 Extension. Let c be an 8-colouring of G − Q. If (i) no colour is seen by all 8 vertices of Q, and
     (ii) no 7 vertices of Q see exactly the same set of 2 colours, then c extends to an 8-colouring of G.
     *(Lean: `k8_alternative`; Hall's theorem and 6.2)*
   - 6.4 **Goal A (open).** Some 8-colouring of G − Q satisfies (i) and (ii).
   - 6.5 G has an 8-colouring. *(6.3, 6.4)* This contradicts 3b.
7. **Case B: G has no 8-clique.** Let Q be a 7-clique. *(by 4)*
   - 7.1 G − Q has an 8-colouring. *(heredity, 3c)*
   - 7.2 Every vertex of Q has at most 3 neighbours outside Q *(3a)*, and no vertex outside Q is adjacent to
     all of Q *(case assumption)*.
   - 7.3 Extension. Let c be an 8-colouring of G − Q. If (i) there are no 2 colours each seen by all 7 vertices
     of Q, and (ii) no 6 vertices of Q see exactly the same set of 3 colours, then c extends to an 8-colouring
     of G. *(Lean: `k7_alternative`; Hall's theorem and 7.2)*
   - 7.4 **Goal B (open).** Some 8-colouring of G − Q satisfies (i) and (ii).
   - 7.5 G has an 8-colouring. *(7.3, 7.4)* This contradicts 3b.
8. Both cases of 5 lead to a contradiction. So the supposition in 1 is false. ∎

Logic: classical. Lean: Lean 4 with Mathlib; every checked theorem depends only on `propext`,
`Classical.choice`, `Quot.sound`. The equivalence of the whole claim with "Case A and Case B are impossible"
is itself checked (`remaining`).

## Reading the two goals

- Each goal is existential: one good colouring is enough. It is enough to prove Goal A for one 8-clique of G
  and Goal B for one 7-clique of G; the prover may choose Q.
- Given 6.3 (resp. 7.3), Goal A (resp. B) is exactly what its case needs: nothing weaker closes the case by
  this route, and nothing stronger is required.
- The negation of Goal A reads: *every* 8-colouring of G − Q has a colour seen by all of Q, or seven vertices
  of Q seeing the same two colours. A proof of Goal A must show that the rest of G cannot force this.

## Legal moves for producing a colouring of G − Q

1. **Line 3c on a smaller graph.** Apply 3c to any graph that has fewer vertices than G and satisfies H. This
   includes G − Q with extra edges added, provided each vertex keeps at most 9 neighbours and no 9-clique
   appears; both conditions must be proved each time. The colouring obtained is a colouring of G − Q with
   the added edges' inequalities built in.
2. **Recolouring.** Change a given colouring of G − Q: recolour a vertex with a colour none of its neighbours
   has, or exchange two colours on a connected component of the vertices carrying them.
3. **Any proved property of G** (below), and any choice of Q.

## Side lemmas (Lean), not on the proof line

They say what G must look like if a goal fails. All are for G as in line 3.

| Case | Statement | Lean name |
| --- | --- | --- |
| A | Two different 8-cliques are disjoint | `eight_cliques_disjoint` |
| A | At most one vertex of Q has only one neighbour outside Q | `low_unique` |
| A | G − Q contains a 6-clique | `disjoint_six_of_minimum_order` |
| A | G − Q is not 6-colourable, also after removing two suitable vertices | `outside_not_six`, `outside_minus_two_not_six` |
| both | One may assume all vertices have degree 9 except at most 7 pairwise adjacent ones | `exists_nearly_regular` |
| B | If an outside vertex x has two neighbours and two non-neighbours in Q, G − Q − x is not 6-colourable | `not_six_of_shared_contact` (stated for any such 7-set) |

## What counts as progress

- A Lean proof of Goal A or of Goal B.
- A statement L with a Lean proof of L and a Lean proof that L implies Goal A or Goal B.
- A statement L with a Lean proof that L implies a goal, where L is strictly weaker than the goal in a way
  that can be said in one sentence.

Not progress: further properties of G that do not come with a proved implication to a goal.

## A test every proposed argument must pass

Replace 9 by 8 and 8 colours by 7 throughout. The claim is then false: the 5-cycle with each vertex replaced
by a triangle, C5[K3], has maximum degree 8, no 8-clique, and no 7-colouring. Its largest clique has 6
vertices, so it is a counterexample of the Case B shape. An argument for Goal B (or for Goal A) whose every
step survives this replacement proves a false statement, so it has a gap. Run the argument on C5[K3] and
find the step that fails; that step is where the number 9 is used. Details: `docs/TOWARD_BK9.md` §34, §40.
