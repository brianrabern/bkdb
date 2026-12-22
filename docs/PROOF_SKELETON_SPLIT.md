# Proof skeleton, route 2: two 4-colourable sides

Status, 22 December 2026: **a skeleton with open lines, not a proof.** The lines are taken from Chris's
candidate proof A353 v2 (`proofs/bk9-candidates/A353-v2.pdf`, 61 pages, prose). Each line carries a tag
saying what has been done to it here. The top frame is in Lean; nothing below line 4 is.

Route 1 is `docs/PROOF_SKELETON.md` (split on the largest clique; Goal A and Goal B). The two routes prove
the same claim and share lines 1–3. Route 2 never splits on the largest clique.

Tags: **[Lean]** kernel-checked. **[quoted]** a published theorem, cited. **[computed]** tested by
enumeration, range stated. **[read]** read line by line, no gap found. **[open]** not checked by us.

## Definitions

As in route 1: graph, k-clique, k-colouring, H(G) ("every vertex has at most 9 neighbours and there is no
9-clique"). Further:

- A *side* is a set of vertices; G[S] is the graph on S with the edges of G inside S.
- A *witness* on a side S is a subgraph of G[S] that is not 4-colourable and is minimal with that property
  under deleting vertices and edges (a 5-critical graph).
- In a witness M of maximum degree 5, a *high* is a vertex of degree 5 and a *low* a vertex of degree 4.
  p(M) = 9·|V(M)| − 4·|E(M)|, which equals (number of lows) − (number of highs).
- A graph is *5-Ore* if it is K5 or arises from two smaller 5-Ore graphs by deleting an edge xy of one,
  splitting a vertex of the other into two vertices of positive degree, and identifying them with x and y.

## Claim

For every graph G: if H(G), then G has an 8-colouring.

## Proof

1. Suppose not. **[as route 1]**
2. Let G be a graph for which the claim fails, with the least number of vertices. **[as route 1]**
3. (a) H(G). (b) G has no 8-colouring. (c) Every graph with fewer vertices that satisfies H has an
   8-colouring. **[as route 1]**
4. **Frame.** If the vertices of G can be divided into two sides each inducing a 4-colourable graph, G has an
   8-colouring. So by 3b: for every division, some side has a witness. **[Lean]** `colorable_eight_of_split`,
   `exists_bad_side`. The whole route is equivalent to **Goal S**: *some division has two 4-colourable
   sides.* **[Lean]** `statement_iff_split : Statement ↔ GoalSplit`.
5. **Local structure of G** (A353 I–III). The ones used most:
   1. Every vertex outside an 8-clique has at most one neighbour in it. **[Lean]** `le_one_of_eight`
   2. A vertex that misses at least two members of a clique sees at most three of it. **[read]**; for
      8-cliques **[Lean]** `le_three_of_eight`
   3. Two vertices that each see all but one member of a clique of order ≥ 5 miss the same member.
      **[read]**; the coefficient behind it **[computed]**, orders 4–7
   4. No triangle has more than 5 common neighbours. **[open]**
   5. Cliques of order 6 and 7 fall into classes of a fixed shape; a 5-clique and a 6-clique meet only in
      two listed ways. **[open]**
6. **The cost** (A353 IV). Consider partial divisions: two disjoint sides B and H without 5-clique, the
   remaining vertices being *holes*. Cost = 5 per hole + on each side (number of edges + number of
   components that are trees of 4-cliques each lying in a 5-clique of G). Take a partial division of least
   cost. Then:
   1. Every hole has at least 4 neighbours on each side. **[read]**
   2. A witness M on a side has maximum degree 5, and all neighbours of a high of M on its side are its
      neighbours in M. **[open]**
7. **No holes** (A353 IV–VI). Among the least-cost partial divisions reachable by a list of cost-preserving
   exchanges, one has no holes and satisfies two tie-breaking conditions. **[open]**
8. **A side that keeps its witness** (A353 VII). Exchanges that swap a vertex of one side with a member of a
   4-clique on the other leave the other side unchanged up to isomorphism. Two sequences of such exchanges,
   one started on each side, commute. If each could end with its side 4-colourable after setting aside
   certain vertices, the two colourings combine to an 8-colouring of G. So for one side H, every state
   reachable by its sequence has a witness. **[read]**, given the properties it cites from 6 and 7, which
   are **[open]**
9. **Counting at a witness** (A353 VIII). At a state chosen by two further maximality conditions, every
   witness M satisfies 2·p(M) = a sum of non-negative charges, one per high and one per low, read off from
   how many neighbours of each kind a vertex has. **[open]**
10. **Kostochka–Yancey.** p(M) = 5 and M is 5-Ore, or p(M) ≤ 2. **[quoted]** Kostochka and Yancey, *A
    Brooks-type result for sparse critical graphs*; constants rechecked.
11. **M is not of the second kind** (A353 IX–XI and XII §§1–3).
    1. *Static theorem* (a statement about graphs, no reference to G): there is no 5-critical graph of
       maximum degree 5, not 5-Ore, whose highs are grouped into cliques of at most 4 with the listed
       contact conditions. **[open]**; one lemma inside it **[computed]** on all 5-Ore graphs to order 17;
       one case tested at random.
    2. Every witness with p ≤ 2 has that grouping. **[open]**
12. **M is not of the first kind** (A353 XII §4 and XIII–XV).
    1. M arises from K5 by *low splits*: replace a low by two non-adjacent highs sharing a new triangle of
       lows. **[open]**; as a statement about 5-Ore graphs **[computed]** to order 17.
    2. After contracting certain triangles, the remaining graph N has 5, 9, 13 or 17 vertices.
       **[computed]** (none at 21). The text lists two graphs at 13 and two at 17; there are three and three.
    3. Each of these is impossible, by a single assignment of forbidden vertices that works for all
       witnesses at once. **[open]**; the third graph at order 17 is not addressed in the text.
13. By 4 and 8 there is a witness; by 10 it is of one of two kinds; by 11 and 12 it is of neither.
    Contradiction. ∎

## Where the weight is

- Lines 6.2, 7, 8, 9 are one connected argument about a finite graph of states (A353 IV–VIII, about 25
  pages). Each cites invariants from the earlier ones. This is the part no test can reach.
- Line 11.1 is the cleanest target: an unconditional theorem about 5-critical graphs. It can be formalised,
  refereed or published on its own.
- Line 12.3 is where the one known inaccuracy sits.

## What a Lean proof needs that is not in Mathlib (to our knowledge)

Kostochka–Yancey for k = 5 with the equality case (line 10); Brooks' theorem; Kőnig's edge-colouring theorem
for bipartite multigraphs; integral flows. Hall's theorem is there. If line 10 is taken as a hypothesis the
Lean result is "Kostochka–Yancey implies the claim". Whether that counts as *proved* under the rule of
evidence is the owner's decision; as the rule stands it does not.

## How the two routes relate

- A proof of Goal S gives Goal A and Goal B for free (both are equivalent to the claim).
- Route 1's side lemmas are route 2's line 5: `le_one_of_eight`, `le_three_of_eight`, `eight_cliques_disjoint`.
- Route 1's sections 41–44 (pattern lemma, rotation, transversal theorems) are not used by route 2. Route 2
  replaces "one clique against the rest" by "two sides, each almost a union of 4-cliques", and replaces
  two-colour exchanges by exchanges between the sides.

## Order of work

1. Close 12.2–12.3 on paper: list the three graphs at each order and treat each. Small, and it is the known
   defect.
2. Formalise 11.1 (static theorem). Self-contained.
3. Formalise 6.1–6.2 (cost, witness of maximum degree 5). Short; everything later needs it.
4. Independent line-by-line reading of 7–9 while 2 and 3 proceed.
5. Decide how line 10 enters Lean.
