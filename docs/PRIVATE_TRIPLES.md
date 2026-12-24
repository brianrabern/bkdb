# Choosing the fourth color first

A special case of [Conjecture 12.1](https://arxiv.org/abs/2612.39535) and
[HIGH_CLIQUES §13.2](HIGH_CLIQUES.md). The general conjecture is open.
A [subsequent argument and check](TRIANGLE_EXCHANGES.md) improves the
78-vertex bound below to 90 and gives a necessary condition at every order
for the triple problem raised at the end of this note.

**Result (argument and finite check).** Suppose the vertices of a finite simple
graph are partitioned into an independent set of degree-four vertices (lows)
and $m$ disjoint four-cliques of degree-five vertices (highs), with no edges
between these cliques. Each low sees at most one high in any one clique.
If $m\le12$, the graph is 4-colorable. Thus an obstruction of this form
needs at least 52 highs and 26 lows, or **78 vertices**. The number of lows
is $2m$ by counting the $8m$ edges from highs to lows. No criticality
assumption on the original graph is needed.

There is also a test at every order. In an obstruction some set of $t$ of
the cliques, where

$$6\le t,\qquad 7t\le4m+5,$$

must meet at least $\lceil(3t-1)/2\rceil$ distinct lows in at least three
neighbors each. The test can be applied to the original graph, before
choosing any colors.

## 1. What color four leaves behind

In each clique mark one high and give it color four. Each high has two low
neighbors, and the four pairs in a clique are disjoint. Call a low *covered*
if it sees a mark and *private* if it sees exactly one. Minimize the number
of covered lows and, subject to that, minimize the number of private lows.
Write $U$ and $P$ for these two sets.

Delete the marks and keep just the remaining triangles and the private lows.
Call the result $R$. A 3-coloring of $R$ suffices. Give every uncovered low
color four. A low with at least two marked neighbors sees at most three colors.
These extensions are independent.

**Packing lemma.** Suppose $c$ cliques each have an unmarked high with
both of its low neighbors private. Then

$$|P|+4c\le 2m.$$

*Proof.* Choose one such alternative in each of the $c$ cliques. Switching
any subset of these marks to their alternatives cannot enlarge $U$, so it
preserves $U$.

Switch just one mark. Its two new neighbors cease to be private. Its two
old neighbors are the only possible new private lows. By the second minimum
both must become private, so each was covered exactly twice.

The old pairs in these $c$ cliques are disjoint. Otherwise switching two
marks sharing an old neighbor uncovers it, since neither new pair meets
its own old pair. Now switch all $c$ marks. Every old endpoint remains
covered by a mark outside the $c$ cliques, since every new pair lies in $P$.
Every original private low also had its mark outside these cliques.
Thus $|P|+2c$ distinct lows are met by $m-c$ pairs. This gives the bound. □

## 2. A small, dense system of triples

Suppose $R$ is not 3-colorable. Choose an induced subgraph $D$ minimal by
vertices with this property. Its minimum degree is at least three, and
every private low in it sees all three of its remaining neighbors, in
different triangles. Write $p$ for the number of these lows and $t$ for the
number of triangles meeting $D$. At least one low is present, so $t\ge3$.

Each participating triangle contributes two or three vertices to $D$,
since a high has only two low neighbors. Let $q$ count the triangles
contributing two. The vertex and edge counts are

$$n=p+3t-q,\qquad e=3p+3t-2q.$$

A 4-critical subgraph of $D$ is spanning by minimality. The
[Kostochka–Yancey bound for four colors](https://arxiv.org/abs/1209.1173)
gives $3e\ge 5n-2$, whence

$$6t+q\le4p+2.$$

Call the vertices of a remaining triangle its three ports. Each low of $D$
records a triple of ports from different triangles. Each port occurs at most
twice. In a triangle contributing two vertices both ports occur twice.
In one contributing three each occurs at least once. In particular, a
triangle with just three occurrences uses three different ports.

Let $c$ count triangles with a repeated port. Counting triple entries gives
$3p\le3(t-c)+6c$, so $p\le t+c$. Each repeated port supplies an alternative
for the packing lemma. Consequently

$$p+4c\le 2m,\qquad 5p\le 2m+4t,\qquad 7t\le 4m+5.$$

The $p$ lows each see at least three of these $t$ original cliques. This
proves the density part of the test at every order.

## 3. The finite check

Permute the three colors on each participating triangle, including the
unused port if there is one. It suffices to make each recorded triple
use at most two colors. Every low of $D$ can then be colored independently.
This contradicts the choice of $D$.

[The checker](../research/blockers/private_triples.py) finds such permutations
for every system with $3\le t\le5$ and
$\lfloor3t/2\rfloor\le p\le2t$, the entire possible range by the counts
above. Hence $t\ge6$.

If $m\le12$, then $7t\le53$ gives $t=6$ or $7$. The bounds
$6t\le4p+2$, $p\le t+c$ and $p+4c\le24$ leave just

| $t$ | $p$ | $c$ | occurrences by triangle |
|---:|---:|---:|---|
| 6 | 9 | 3 | 6, 6, 6, 3, 3, 3 |
| 7 | 10 | 3 | 6, 6, 6, 3, 3, 3, 3 |

Both have $p=t+c$, so every triangle with a repeated port uses all six
occurrences. The checker rules out these two cases too. This proves the
claimed result. □

## Reproduction and scope

From the repository root, with Python 3.10 or later and the Lean toolchain
and Mathlib dependencies of bk9-core installed, run

    python3 research/blockers/private_triples.py
    cd proofs/bk9-core
    lake env lean PrivateTriples.lean

The Python calculation lists multisets of group triples. It orders groups
by decreasing incidence count and takes a lexicographically least multiset
under the remaining group permutations. It checks coverage by multiplying
each representative by its orbit size and number of row orderings, then
comparing the sum for each degree sequence against an independent recurrence
that removes any first triple on labeled groups.

At each group, assign its occurrences to ports in order of first use.
For degrees 3, 4, 5, 6 the numbers of assignments are 1, 9, 15, 15.
The checker allows repeated rows. It fixes the first triangle's permutation
by color symmetry and intersects bit masks for the others. For each passing
assignment it checks a surviving coloring directly on every triple.

| Groups | Triples | Group incidence orbits | Port assignments |
|---:|---:|---:|---:|
| 3 | 4 | 1 | 729 |
| 3 | 5 | 1 | 3,375 |
| 3 | 6 | 1 | 3,375 |
| 4 | 6 | 5 | 34,785 |
| 4 | 7 | 3 | 84,375 |
| 4 | 8 | 1 | 50,625 |
| 5 | 7 | 48 | 872,370 |
| 5 | 8 | 78 | 11,928,600 |
| 5 | 9 | 41 | 21,110,625 |
| 5 | 10 | 7 | 5,315,625 |
| 6 | 9 | 64 | 216,000 |
| 7 | 10 | 724 | 2,443,500 |

The last two rows use only the two displayed degree sequences. The total
is 42,063,984 port assignments. They are not counts of nonisomorphic graphs.

[PrivateTriples.lean](../proofs/bk9-core/PrivateTriples.lean) proves
the packing lemma for abstract families of pairs and the final inequalities
conditional on the graph counts, density theorem and finite exclusions.
Both checked declarations use only the standard axioms. The graph reduction,
application of the density theorem and Python computation are outside that
Lean check. This file is independent of both BK proofs.

## What remains

The natural next question is whether every system of triples on triangles,
each triple meeting three different triangles and each port used at most
twice, admits permutations avoiding a three-color triple. An affirmative
answer would settle the entire independent-low, four-clique case by the
first paragraph of §1 alone. A negative answer would still leave the
freedom to choose different marks. A bad system for one choice of marks
would not refute Conjecture 12.1.
