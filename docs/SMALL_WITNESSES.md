# The small witnesses in the gap-two argument

**Status — argued.** This note has not been checked in Lean.

Following [§§33 and 35](https://github.com/brianrabern/bkdb/blob/75e37cd/docs/TOWARD_BK9.md)
and [Large boundary](LARGE_BOUNDARY.md). Paper proof, not formalised.
We use the independent-triple reduction of §35. The bound on the number
of highs saves the classification of 7-critical graphs on 13 vertices.
The clique case below uses a small table of integers instead of graph SAT.

**Lemma.** Let M be vertex-minimal subject to not being 7-colourable,
K8-free, with maximum degree at most eight and at most eight vertices
of degree eight. Then M has at least 17 vertices.

All degrees in M are seven or eight. Write h for the number of eights,
and n for the order. Then 2e(M)=7n+h, so n and h have the same parity.
Every nontrivial cut has at least seven edges by independently colouring
its two sides and randomly permuting one palette.

## 1. Reduction to a seven-clique

Use [Gallai's decomposition](https://kostochk.web.illinois.edu/docs/2012/cpc11bs.pdf):
a k-vertex-critical graph on at most 2k−2 vertices is a nontrivial join
of critical factors. Split until each factor is a singleton or has
order at least 2r−1 with chromatic number r≥3. A non-singleton factor
has excess (order minus chromatic number) at least two. In a factor
of chromatic number r every vertex has total degree at least k−1
plus the sum of the excesses of all the other factors.

For k=8 and maximum degree eight no non-singleton factor can occur
in a nontrivial join. This excludes n≤14. For k=7 and maximum degree
eight on at most twelve vertices the possibilities are K7 and
the join of K4 with a five-cycle. Indeed with a singleton the total
excess is at most two, so any non-singleton factor is 3-critical
on five vertices. Without a singleton there must be two factors,
each of excess two, so both have chromatic number three, not summing
to seven.

Suppose n=15 or 16. There is an independent triple. Otherwise the
complement is triangle-free, with minimum degree n−9. It cannot be
bipartite since then M contains K8. A shortest odd cycle of length
q≥5 has at most two neighbours on it from each outside vertex,
giving q(n−9)≤2n. At 16 this is impossible. At 15 equality forces
the complement to be 6-regular as in [Gap two §2](GAP_TWO.md#2-witness-bounds)
(the five-cycle count there is independent of this lemma),
violating h≤8.

Delete an independent triple T. The remainder is not 6-colourable.
Take an induced 7-vertex-critical subgraph N. If it has 13 vertices,
n=16 and

    e(N) ≤ (7·16+8)/2 − 3·7 = 39.

But [Kostochka–Yancey, Theorem 3](https://arxiv.org/pdf/1209.1050)
gives at least ceil((40·13−28)/12)=41 edges, applied to a minimal
non-6-colourable spanning subgraph of N. Hence |N|≤12.

The join of K4 and a five-cycle cannot occur. The four clique vertices
are saturated. Colour the rest of M outside the join by minimality.
Each cycle vertex has at least five colours available. Partition the
cycle into two independent pairs and a singleton. Each class has
at least three common colours, so use three distinct colours and
give the four remaining colours to the clique. This contradiction
leaves a K7, say A.

## 2. A vertex seeing six of A

For u outside A put p(u)=|N(u)∩A|. No p is seven. Suppose p(u)=6,
and write v for its non-neighbour in A. The six common clique vertices
each have five neighbours in their clique and both u and v.

If one of the six has no further neighbour, colour L=M−(A∪{u})
first and give u and v the same colour, possible since each sees
at most two vertices of L. Among the other six colours the six clique
vertices have lists of size at least five and one has all six, so Hall
extends. Therefore each of the six has a unique neighbour in L and
each is high. In particular at most two highs remain in L. Let W
be the set of the six contacts in L, ignoring multiplicity. As above
all W must receive a common colour in every colouring of L, since
otherwise the union of the six lists has size six.

If W is a singleton, the cut around A, u and that vertex has size
at most 2+2+2=6, impossible. Otherwise join any two distinct members
of W. This produces a non-7-colourable graph on at most eight vertices,
hence K8. In particular |L|=8 and the only missing edge in L is that
pair. Thus |W|=2 and each member already has six neighbours in L.
Together they can take at most four contacts, not six. We have proved
p≤5 throughout.

## 3. Pairing outside A

Let J be the complement of M−A on l=n−7 vertices. An edge of J is
a pair we can give one colour. Let a be the number of highs in A,
and m the sum of the weights p outside A. Counting contacts yields

    m=7+a,     d_J(u)=p(u)+l−8−[u is high].

We need l−7 disjoint pairs of weight sum at most six, with at most
one pair of sum six. Indeed pair their endpoints and use singletons
elsewhere, obtaining seven colour classes. Every vertex of A has
at least five colours available. A six-vertex Hall failure needs two
classes each hitting six vertices of A. A seven-vertex failure needs
one class hitting all seven. Both are excluded by the weight limits.

Here are upper bounds (in fact maxima) on the number of unordered
pairs of entries of nine integers from 0 to 5 with sum m, for the two
indicated thresholds on the pair sum. Pad shorter lists by zeroes.

| m | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|---|---|
| ≥6 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| ≥7 | 1 | 1 | 2 | 2 | 3 | 3 | 4 | 5 |

For a direct finite check take counts c1,…,c5 with Σi·ci=m and
Σci≤9. Sum ci·cj for i<j with i+j above or equal to the threshold,
plus binomial(ci,2) for 2i above or equal. The
[check script](../research/check_small_witnesses.py) evaluates both
this formula and the pairs of the sorted lists independently.

**l=8.** There is an edge of J since M is K8-free. Suppose all
edges have weight sum at least seven. A maximum weight p is four
or five and its vertex has at least p−1 neighbours, each of weight
at least 7−p. Thus m≥p+(p−1)(7−p)=13. But

    e(J)=m−(7+h)/2 ≥ m−7

since h is odd and at most seven. For m=13,14 this exceeds the
second row. Hence a suitable pair exists.

**l=9.** Here e(J)=m+1−h/2≥m−3. By the first row there is an edge
of weight sum at most five. Take a minimum-weight edge xy of sum w,
and let s=m−w. On deleting its ends at least

    e(J)−d_J(x)−d_J(y)+1 ≥ s−4

edges remain. If s≥5, fewer than s−4 pairs among the remaining
weights have sum at least seven, by the second row (zero for s=5,6).
Thus a suitable second edge exists.

If s≤4 then w≥3 and m≤9. There must be two disjoint edges somewhere
in J. Otherwise the edges form a star or a triangle with possible
isolates. A star leaves an independent eight-set in J. A triangle
would imply m≤6 since d_J(u)≥p(u). For any two disjoint edges the
sums are each at least three and together at most nine. They therefore
satisfy both desired upper limits. This proves the lemma.

## Consequence

The extremal witness from [Exchange boundary](EXCHANGE_BOUNDARY.md)
has h≤8, and [Large boundary](LARGE_BOUNDARY.md) reduced its order
to at most 16. The lemma excludes it. Thus under the stated minimum-order,
K8-free and |G|>30 hypotheses the gap P−W is at least three. In
particular every least (7,1) division has at least three matching edges
with both ends of degree nine. This is a statement about the simultaneous
choices in a counterexample. It does not assert that an arbitrary pair
of ends from a larger matching can be inserted.
