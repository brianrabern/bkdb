# A candidate for the central lemma: critical graphs whose highs form cliques

22 December 2026, 19:15 PST. Status: **conjecture; settled by exhaustive search for graphs with at most six
highs.** Nothing here is proved in Lean. The purpose is to name the statement a proof from the Book would turn on.

## 1. The class and the operation

Let 𝒞 be the class of 5-critical graphs of maximum degree 5 in which the vertices of degree 5 (the *highs*)
induce a disjoint union of cliques. The other vertices have degree 4 (the *lows*).

A *low split* replaces a low a by two non-adjacent new vertices x and y, each taking two of the four
neighbours of a, and adds a triangle of new lows adjacent to both x and y. It is the composition with K5 of
Ore and Hajós, so it preserves 5-criticality, and it preserves 9·|V| − 4·|E|. The result is again in 𝒞 when
each of x, y takes only lows, or both ends of a 2-clique of highs.

Known members: K5 (no highs); O5 (two highs), which is the low split of K5; C5[K2] minus a vertex, called X
below, and the graph Γ of §47(d) (four highs each, forming a 4-clique).

## 2. The conjecture

> **Conjecture.** Let M be in 𝒞. If no vertex outside a 4-clique of highs has two neighbours in that clique,
> then M is 5-Ore.

Equivalently: every graph in 𝒞 that is not 5-Ore has a 4-clique of highs and a vertex outside it with two
neighbours in it. X and Γ are the smallest such graphs.

Known cases: independent highs (Kostochka, Rabern and Stiebitz, Theorem 1.8: a critical graph with χ = Δ = 5
and independent highs is O5); highs forming one clique (§47(d), `CLIQUE_HIGHS.md`).

This is Lemma F of `BOOK_SKELETON.md` **without the hypothesis that a low sees at most two highs**, and with
the groups taken to be the cliques of highs. That hypothesis is the main output of the exchange system
(Lemma D, manuscript VIII §§2–4).

**A wrong version, recorded.** A first formulation said that every graph in 𝒞 arises from K5, X or Γ by low
splits. The search refuted it at 14 vertices: composing Γ with K5 along an edge between two lows (delete the
edge, attach a 4-clique of new lows, two to each end) gives a graph in 𝒞 with no pair of non-adjacent highs
sharing a low triangle. The non-Ore graphs in 𝒞 found so far are X, Γ and their Ore compositions with K5,
in either role.

## 3. Evidence (computed)

`research/blockers/high_cliques.py`, run on the cloud workspace with python-sat. For n vertices and a list
of clique sizes for the highs, the search is a SAT instance with exact degrees and every edge critical;
4-colourable candidates are cut off lazily; it stops when the instance is unsatisfiable, so each line is
exhaustive. A graph that is not 5-Ore has 9n − 4e ≤ 2, that is n ≤ 2h + 2 for h highs.

| Highs h | Clique sizes | Orders searched | Graphs found |
|---|---|---|---|
| 2 | (1,1) | 9 (control) | O5 |
| 4 | all 5 partitions with parts ≤ 4 | 7 to 10 (all orders with n ≤ 2h + 2) | X at n = 9 and Γ at n = 10, both with sizes (4) |
| 6 | all 9 partitions | 9 to 13 | two graphs at n = 13 with sizes (4,1,1): the two low splits of X at its vertex without high neighbours |
| 6 | all 9 partitions | 14 (the last order with n ≤ 2h + 2) | three graphs with sizes (4,1,1): Ore compositions of Γ with K5 (one along an edge, two low splits); sizes (3,3): none (5,950 candidates, 166 s); the other seven partitions: none |
| 8 | all 15 partitions | 10 to 13 (orders up to 18 are possible) | none |

**Proposition (computed, with Kostochka–Yancey quoted).** The conjecture holds for graphs with at most six
highs. The graphs in 𝒞 with at most six highs that are not 5-Ore are exactly seven: X (9 vertices), Γ (10),
two on 13 vertices and three on 14 vertices, the last five being Ore compositions of X or Γ with K5.
(The number of highs is even. With no high the graph is K5 by Brooks. With two highs: §47(d) for adjacent
highs, Kostochka–Rabern–Stiebitz for non-adjacent ones. With four and six highs: the table, which covers every
order allowed by n ≤ 2h + 2.)

In every graph found that is not 5-Ore, a vertex outside the 4-clique of highs has two neighbours in it. No
graph was found that satisfies that condition and has a low with three high neighbours. So within these
orders the hypothesis "a low sees at most two highs" is never what excludes a graph. The Lean theorem
`BK9.V3.Static.impossible` is consistent with every line, as it must be.

## 4. What it would change in the proof

Lines 7 and 8 of the skeleton would read:

7′. The highs of the witness M induce disjoint cliques: adjacent highs have the same four opposite neighbours.
8′. A 4-clique of highs together with its four opposite neighbours is an 8-clique of G, and no outside vertex
    sees two vertices of an 8-clique (Lemma A). So by the conjecture M is 5-Ore.

Lemma F (7,810 lines of Lean) would be replaced by the conjecture, and the bound "a low sees at most two
outside highs" in Lemma D would no longer be needed for line 8. Lines 9 to 12 are untouched; line 9 (Lemma G)
uses that bound too, so it would need its own look.

## 5. What is missing

1. A proof. Kostochka–Yancey gives lows − highs ≤ 2 for a graph that is not 5-Ore, so the lows carry at most
   two more edges than vertices and almost every low component has at most one cycle. We have no argument
   beyond that.
2. Line 7′ for all highs. In the Lean proof some highs ("inactive", on protected labels) are first removed
   by a reduction; whether line 7′ holds before that reduction has not been checked.
3. Larger orders. See the table for where the evidence stops.
