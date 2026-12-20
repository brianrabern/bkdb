# Toward Borodin–Kostochka at Δ = 9, after K6 (20 December 2026)

**Status: nothing here is a proof of K7, K8 or K9 at Δ = 9. No rung was gained.** This file records what was
tried after K6 (proved in Lean by `cvlessis/bkdb`, `proofs/k6-free`), what stops, and which statements would
suffice. Labels as in `docs/FOR_K6_FREE.md`: **argued**, **quoted** (a published theorem, taken from its abstract
or an extract, not from the full text), **open**.

## 1. Where things stand at Δ = 9

| Every graph with χ ≥ Δ = 9 contains | Source |
| --- | --- |
| K5 | Borodin–Kostochka; Cranston–Rabern arXiv 1305.3526 (quoted) |
| a K4 of vertices of degree 9 | Cranston–Rabern (quoted) |
| K6 | `proofs/k6-free`, Lean (`docs/EXTERNAL_K6.md`) |
| K3 ∨ E6 (a triangle with six common neighbours) | **equivalent to the conjecture** (Cranston–Rabern arXiv 1203.5380, quoted) |

Galindo–McDonald (arXiv 2408.12693, quoted) get K3 ∨ E6, or K3 ∨ E6 minus a few edges, for vertex-critical graphs
under forbidden-substructure hypotheses, with (2,3,3) Mozhan partitions. So the target is K3 ∨ E6, not K9, and the
known unconditional results stop at K6.

## 2. What a published theorem gives for free (argued from one quoted theorem)

**Quoted** (Rabern, arXiv 1202.5855, with p = 1): a vertex-critical graph F with χ(F) ≥ Δ(F) ≥ 4 whose vertices
of degree at least χ(F) induce a graph with clique number at most (χ(F) + 1)/2 − 2 is K_χ(F) or O5.
The bound is 1 for χ = 6, 2 for χ = 7 and 8, 3 for χ = 9.

Let G be vertex-critical with χ = Δ = 9 and no K9. Peel maximal independent sets: I_1 maximal independent in G,
I_2 maximal independent in G − I_1, and so on. After j steps every remaining vertex has a neighbour in each
I_i, so Δ(G − I_1 − … − I_j) ≤ 9 − j while χ ≥ 9 − j. Apply the theorem to a vertex-critical induced subgraph
F of what remains with the same chromatic number. Call a vertex *exact* if it has degree 9 in G and exactly one
neighbour in each I_i peeled so far.

* **j = 0.** The vertices of degree 9 contain a K4 (this is Cranston–Rabern's statement).
* **j = 1.** For every maximal independent set I_1: G − I_1 contains K8, or a **triangle of exact vertices**.
* **j = 2.** For every such I_1, I_2: what remains contains K7, or a **triangle of exact vertices**.
* **j = 3.** For every such I_1, I_2, I_3: what remains contains K6, or an **edge of exact vertices**.

(**argued**: in each case χ(F) = 9 − j, or F is a larger complete graph by Brooks; the high vertices of F have
degree exactly 9 − j in F, hence degree 9 in G and exactly one neighbour in each I_i.)

Consequences.

1. **K8 at Δ = 9 would follow from: every vertex-critical G with χ = Δ = 9 has a maximal independent set I such
   that no triangle of G − I consists of vertices of degree 9 with exactly one neighbour in I.** Likewise K7
   with two peeled sets. (**argued**; whether such sets exist is **open**.) These are statements about
   independent sets only; no optimal partition is involved.
2. For a search for a counterexample these are necessary conditions that hold for *every* choice of the
   peeled sets, which makes them strong filters on a candidate graph.
3. The (k, r) frame of `docs/FRAME.md` is the same thing with the r peeled sets chosen together, as the
   r-colourable side of an optimal partition; "exact" is "high in J".

## 3. Why the engine of the K6 proof stops at r = 3 (argued)

Read from §2 of their manuscript, for a split 8 = k + r at Δ = 9.

* **The witness count.** A vertex that would spoil a departure has at least k − 1 neighbours on the large side,
  r in the rest of the small side and r on the mark: k + 2r − 1 in all, against Δ = k + r + 1. This is a
  contradiction exactly when r ≥ 3. At r = 2 it is an equality (such vertices exist only with degrees exactly
  5, 2, 2), and the bound "at most two witnesses" becomes "at most three of one kind and any number of the
  other", so it can happen that no departure is permitted. At r = 1 the count is two short.
* **The marks.** For r = 3 the mark is a K4, and a tracked triangle stays inside one 5-clique. For r = 2 the
  mark is an odd cycle and the tracked object is a path whose vertex set changes by one vertex per visit, with
  nothing confining it. For r = 1 the mark is an edge, the tracked object is a single vertex, and successive
  tracked vertices only form a walk in G.
* **The step "every high lies in R_0"** therefore has no proof for r ≤ 2. If it held, the highs would induce a
  bipartite graph (r = 2) or an independent set (r = 1), and §2 above would give K7 and K8, up to the open
  lemma of `docs/FOR_K6_FREE.md` §4 about non-removable vertices.
* **Tight states.** In a graph that has K6 but no K7 a (5,3) state can have the hole inside a K6 component of
  A + h, so the first step of their §2 is no longer available. Keeping r = 3 and asking for a larger clique
  does not work as it stands.

So the K6 argument does not extend by changing parameters. K_{Δ−3} is what it gives (r = 3 is the smallest r
with a contradiction in the count, hence the largest k).

## 4. Targets, in the order we would try them

1. **The open lemma on non-removable vertices** (`docs/FOR_K6_FREE.md` §4 and §2 item 3). It is needed by every
   rung, because the published theorems are about vertex-critical graphs and the partition only controls
   removable vertices. Lean tools for it exist (`proofs/k6-free-additions/Cross.lean`).
2. **The (6,2) split with triangle marks only.** The equality case of the count leaves witnesses with degrees
   exactly 5, 2, 2. Decide whether those can be excluded; if so, extend to longer odd cycles with the odd-cycle
   tools of `lean/BK/`.
3. **The independent-set statement of §2**, attacked directly: choose I by an extremal rule and show that a
   triangle of exact vertices can be destroyed by a local exchange. One exchange was tried by hand (replace the
   unique neighbour a of an exact vertex x by x); it preserves a triangle whose three vertices have the same
   neighbour in I, so K4's with one vertex in I are the first case to handle.
4. **A density argument with the degree cap.** Kostochka–Yancey gives average degree at least 8.75 − 4.75/n for
   a 9-critical graph that is not K9 (`docs/FOR_K6_FREE.md` §5); the conjecture is the statement that with
   Δ ≤ 9 no such graph exists. Galindo–McDonald describe graphs with χ = Δ = 9 and average degree above 8.75
   that avoid their substructures but are not vertex-critical (quoted). A potential-method proof that uses
   Δ ≤ 9 would be a different route from all of the above.

## 5. What was tried in this round, and the result

* r = 1 and r = 2 versions of the reference-state argument, by hand: they fail for the reasons in §3.
* Forcing common neighbours of the K4 mark in a (5,3) state (to reach K3 ∨ E6 directly): in a 5-colouring of
  A, each unique supplier of a colour at a mark vertex is either adjacent to the whole mark or has three
  neighbours in the rest of R that block it. Nothing forces the first alternative. No result.
* Using the K6 theorem as a black box on subgraphs of a counterexample: gives nothing beyond "every
  non-8-colourable induced subgraph contains K6".

## 6. Two normalisations of a counterexample, and why "s" runs out (20 December, later)

The table of `docs/FOR_K6_FREE.md` §5 is about a 9-critical spanning subgraph G′ (edges deleted). The author of
`proofs/k6-free` passed on a second table, for a counterexample G of minimum order and, among those, with the
maximum number of edges (edges added): if every vertex of degree 9 has at most s neighbours of degree 9, the
order is at most 8, 9, 9, 9, 10, 12, 15, 25 for s = 1, …, 8, and unbounded for s = 9.

**Reproduced (computed), from one fact:** in such a G the vertices of degree 8 form a clique K_l, l ≤ 8. Then each
has 9 − l neighbours of degree 9, there are l(9 − l) ≤ 20 edges between the two kinds, and
n ≤ l + l(9 − l)/(9 − s). Maximising over l gives exactly the eight numbers above (for s = 1 after excluding
K9). We do not know that this is how the table was obtained; it is the count that reproduces it.

**The fact (argued; one quoted lemma).** If x, y have degree 8 and are not adjacent, G + xy has the same order,
more edges, Δ ≤ 9 and χ ≥ 9, so it is not a counterexample and contains a K9 through x and y. Then G contains a
K8 (the K9 minus y) and y has seven neighbours in it. Cranston–Rabern (arXiv 1203.5380, quoted): in a
vertex-critical graph with χ = Δ ≥ 9 of minimum order, a vertex outside a (Δ − 1)-clique has at most four
neighbours in it.

**Consequences.**

* At most 20 vertices of degree 9 have a neighbour of degree 8. So for n ≥ 29 some vertex of degree 9 has nine
  neighbours of degree 9: in this normalisation the column s = 9 is not one case among nine, it is every
  counterexample on at least 29 vertices. A bound for s = 9 is a bound on the order of a counterexample
  outright. No count of low and high neighbours can give it, and neither can Kostochka–Yancey (the average
  degree is at least 9 − 8/n, above 8.75).
* The two tables are about different graphs and do not combine: G is as dense as possible (at most 8 vertices
  of degree 8), G′ as sparse as possible (at least 0.75n − 4.75 of degree 9, possibly many of degree 8).
  Degree statements about G say little about G′.
* What is left in this normalisation is purely local: G is 9-regular outside at most 28 vertices, so the
  question is which graphs can be the neighbourhood of a vertex all of whose neighbours have degree 9.

## 7. The linear term of the cost is free (argued)

In §2 of the manuscript every comparison is between two states with the same |A| (the hole changes side
or one vertex is exchanged for one). So the term −2|A| is never used, and the whole of §2 holds at any state
that minimises e(A) + e(R) among the states with a given |A|. Take |R| as large as possible first, then
e(A) + e(R) as small as possible. At such a state, for **every** v ∈ A the set R + v is not 3-colourable
(otherwise v could move and |R| would grow). Hence every vertex of A has at least three neighbours in R, every
vertex of J has at most six neighbours in J, and every vertex of A with exactly three neighbours in R has them
coloured differently in every 3-colouring of R. This is `Optimal.degIn_J_le_six` and
`Optimal.not_colOn_cross_of_six` of `Cross.lean` without the K6-free hypothesis and for all of A, at the price
of a different optimum. Not in Lean (their `Optimal` is defined with the fixed cost). It does not by itself
settle the open lemma of `docs/FOR_K6_FREE.md` §4.
