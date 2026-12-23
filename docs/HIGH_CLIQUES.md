# A candidate for the central lemma: critical graphs whose highs form cliques

22 December 2026, 19:25 PST. Status: **conjecture, with exhaustive computer evidence for small orders.**
Nothing here is proved. The purpose is to name the statement a proof from the Book would turn on.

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

> **Conjecture.** Every graph in 𝒞 arises from K5, X or Γ by low splits.

Known cases: independent highs (Kostochka, Rabern and Stiebitz, Theorem 1.8: the graph is O5 when it has a
high and maximum degree 5); highs forming one clique (§47(d), `CLIQUE_HIGHS.md`).

**Consequence.** In X and in Γ some vertex outside the 4-clique of highs has two neighbours in it, and such a
vertex cannot be split inside 𝒞 (a new vertex adjacent to a high must be adjacent to its whole clique). So
the conjecture gives:

> **Corollary.** A graph in 𝒞 in which no vertex outside a 4-clique of highs has two neighbours in it arises
> from K5 by low splits. In particular it is 5-Ore.

This is Lemma F and Lemma G of `BOOK_SKELETON.md` together, **without the hypothesis that a low sees at most
two highs**. That hypothesis is the main output of the exchange system (Lemma D, manuscript VIII §§2–4).
The corollary also does not mention density, so it would not need Kostochka–Yancey (Lemma E).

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
| 6 | all 9 partitions | 14 | see the status log |
| 8 | all 15 partitions | 10 to 13 | see the status log |

In every graph found that is not 5-Ore, a vertex outside the 4-clique of highs has two neighbours in it. No
graph was found that satisfies that condition and has a low with three high neighbours. So within these
orders the hypothesis "a low sees at most two highs" is never what excludes a graph. The Lean theorem
`BK9.V3.Static.impossible` is consistent with every line, as it must be.

## 4. What it would change in the proof

Lines 7 to 9 of the skeleton would read:

7′. The highs of the witness M induce disjoint cliques: adjacent highs have the same four opposite neighbours.
8′. By the conjecture M arises from K5, X or Γ by low splits. A 4-clique of highs together with its four
    opposite neighbours is an 8-clique of G, and no outside vertex sees two vertices of an 8-clique
    (Lemma A). So M arises from K5.

Lemmas E and F and the bound "a low sees at most two outside highs" in Lemma D would no longer be needed
(about 15,000 lines of Lean). Lines 10 to 12 are untouched.

## 5. What is missing

1. A proof. The natural attempt is the one of Kostochka, Rabern and Stiebitz: show that a graph in 𝒞 other
   than K5, X, Γ has two non-adjacent highs with a common triangle of lows, and contract.
2. Line 7′ for all highs. In the Lean proof some highs ("inactive", on protected labels) are first removed
   by a reduction; whether line 7′ holds before that reduction has not been checked.
3. Larger orders. The evidence stops at 13 vertices.
