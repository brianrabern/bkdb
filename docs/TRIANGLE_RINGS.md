# Coloring through cycles of high triangles

[Counting repeated contacts](TRIANGLE_PORTS.md) gives a subsequent
partial answer for mixed families and a four-color theorem for
low edges meeting at most two triangles.

Can 3-connectivity let us choose the [agreements](SIGNED_CONTACTS.md)
without creating a cycle? There is a small reason to change the question.
Sometimes no choice of agreements works, even though **every** coloring
of the highs extends.

Take high triangles $A,B$ with vertices indexed from 0 to 2. Make
three low triangles. Each entry $ij$ below is a low vertex joined to
$A_i$ and $B_j$. Each line is one low triangle.

    00   01   12
    02   20   21
    10   11   22

Equal colors between $A$ and $B$ give a matching. To meet all three
lines it would have to be perfect. The six permutations, written as the
images of $0,1,2$, miss at least one line each.

| Permutation | A missed line |
| --- | --- |
| 012 | 2 |
| 021 | 3 |
| 102 | 2 |
| 120 | 3 |
| 201 | 1 |
| 210 | 1 |

Yet a low triangle could block only if all three vertices saw the
same two distinct colors. Two of its vertices share an $A$-neighbor
and see different $B$-neighbors. So it always extends. The graph
is 3-connected. The [example check](../research/blockers/ring_examples.py)
tests every deletion of at most two vertices and all 576 proper
assignments of four colors to the highs.

## Two theorems

Let $G$ be a finite simple $K_5$-free 3-connected graph of maximum
degree at most five. The vertices of degree five, the *highs*, induce
disjoint triangles. A *piece* is a component induced by the other
vertices, the lows. A set is *tiled* if it partitions into connected
induced subgraphs of order at least two that remain connected on
deleting any one vertex. An edge counts. In trees this means having
a perfect matching.

Assume single contact on tiled pieces. Each vertex of such a piece
has at most one neighbor in each high triangle.

**Theorem 1.** If each tiled piece meets at most two high triangles,
$G$ is four-colorable.

Thus when pieces are drawn as edges between high triangles, cycles,
parallel edges, and arbitrary overlaps between cycles are allowed.
We need no restriction on the number or attachments of untiled pieces.

**Theorem 2.** If each tiled piece meets at most three high triangles
and has at least two leaves, $G$ is four-colorable.

The proofs are separate. The first is [proved in Lean](../proofs/bk9-core/TriTwo.lean)
from the graph hypotheses. The second uses the four-critical density
bound of Kostochka and Yancey. The [Lean proof of the second](../proofs/bk9-core/TriPairs.lean)
takes that bound as an explicit input. Neither proof needs an order bound
or criticality of $G$.

## What is the price of one piece?

Use only the first three colors on the highs. Put the four colors
on each low's list and delete the colors of its high neighbors.
A piece *blocks* if the resulting lists admit no coloring. Keep only
the pieces that can block for some assignment.

We recall the [cut argument](SIGNED_CONTACTS.md#follow-one-color).
Every blocked piece $U$ is a Gallai tree. Every low in it has degree
four, with distinct colors on its high neighbors. Otherwise we can
color toward a surplus. At a cut vertex the colors that fail to
extend on the two sides partition its list. On a block the resulting
lists are identical, and this applies in particular to the original
lists on the noncut vertices of an end block. The common list there
is precisely the set of colors blocked at its attachment by that
end block. Following the fourth color through the cuts shows that
$U$ is tiled.

Write $b(U)$ for its number of edges to highs. Thus

$$
b(U)=\sum_{x\in U}(4-d_U(x))\ge4
$$

by the [low boundary lemma](LOW_SLIDES.md#the-reduction). For a
triangle $Q$ meeting $U$, fix all other high colors. Let $r(U,Q)$
count the permutations of the three colors on $Q$ that block $U$.
The fixed colors can be different for different $Q$.

**Counting lemma.** If every potentially blocking piece satisfies

$$
3\sum_{Q\text{ meeting }U} r(U,Q)<2b(U)
$$

for all such choices of fixed colors, $G$ is four-colorable.

*Proof.* Otherwise take an inclusion-minimal family of pieces that
cannot simultaneously be colored by first coloring the highs with
three colors. At each of the $t$ triangles meeting this family, omit
one incident piece and solve the rest. Now vary just this triangle.
Every one of the six permutations must fail at some incident piece.
Hence the sum of all the rejection counts is at least $6t$.
But the pieces use at most $9t$ edges to highs in all, giving
$18t<18t$. $\square$

The freedom to choose a different starting coloring at each triangle
is important. There need be no single coloring witnessing all the
lower bounds. See [chargeColor](../proofs/bk9-core/TriRingSum.lean).

## Proof of Theorem 1

A blocking piece cannot meet just one high triangle. Each low would
have at least three neighbors in the piece, so an end block would
be a four-clique. Its three noncut vertices would see the same high
by equality of lists. That high and the attachment would separate
these vertices from the rest. For a single block we can name any
vertex as attachment. A piece with no high neighbors is already
excluded by $b(U)\ge4$.

Suppose then that $U$ meets $Q$ and $R$. We prove

$$
3r(U,Q)< b(U).
$$

Interchanging $Q,R$ will give the counting lemma. Here are the
bounds needed.

| Bad permutations at $Q$ | Minimum boundary proved |
| --- | --- |
| 1 | 4 |
| 2 | 7 |
| 3 | 10 |
| 4 or more | Impossible |

**Two bad permutations.** Consider the noncut vertices at an end,
or all vertices if $U$ is a single block. In each bad permutation
they see the same set of external colors.

They can meet only one port of $Q$. Indeed if two of them meet
different ports, the color of each port must be supplied at the
other vertex by its unique contact in $R$. This fixes two positions
of the permutation, hence the entire permutation. Nor can two
vertices meet different ports of $R$. Those two different colors
would have to be supplied by two different ports of $Q$.

Thus a single block would have at most two high neighbors, contrary
to 3-connectivity. At each end of a multiblock piece there must be
exactly two high neighbors of the noncut vertices, one in each
triangle. Otherwise deleting the sole neighbor and the attachment
would separate off the end. This is the key use of connectivity.
See [the two-port argument](../proofs/bk9-core/TriRing.lean) and
[the end blocks](../proofs/bk9-core/TriRingEnds.lean).

If $b(U)<7$, the boundary lemma now leaves only two four-cliques
joined by one bridge. A singleton side would have a low leaf with
three high neighbors, which is impossible here. On each side the
two high neighbors must agree in color. Two such equalities holding
in two different permutations must use the very same pair of ports,
since two different positions would determine the permutation.
The bridge ends have no high neighbors, so this pair separates $U$.

**Three bad permutations.** At either end the two ports cannot agree
in all three permutations, since fixing one position leaves only
two choices. Every noncut vertex must therefore see both ports.
Each end is a cycle, possibly a triangle. Choose two different ends.
Their pairs $(a,b),(c,d)$ have $a,c\in Q$ and $b,d\in R$.
In particular $a\ne c$, as each port has just three low neighbors
and each end uses at least two.

In a bad permutation $a$ must avoid the color of $b$ and $c$ must
avoid that of $d$. This gives four ordered choices before requiring
the two colors to differ. At least one choice is on the diagonal.
The remaining choices determine the permutation. Thus at most
three permutations fail.

Finally cut off the two ends, retaining their attachments in the
middle. The attachments are different. Each end blocks the fourth
color at its attachment, and two sides at the same vertex cannot
both block it. The middle is a connected Gallai tree with at least
two vertices. Each attachment has degree at most two in it, so the
middle is not a four-clique. By the low boundary lemma the middle
costs at least six. Each end by itself costs at least six too.
Counting a cut vertex twice adds four to the sum of the boundaries.
Consequently

$$
b(U)\ge6+6+6-4-4=10.
$$

This proves the strict bound. The proof counts each piece just once,
irrespective of the cycles in the network. $\square$

[Lean boundary calculation](../proofs/bk9-core/TriRingCost.lean)

## Proof of Theorem 2

For each potentially blocking piece choose one leaf. It sees three
high neighbors, one in each of three triangles. The other leaf
must meet the same three triangles. Thus each triangle contributes
to at most four chosen leaves, since each choice costs at least
two of its nine contacts.

Keep just the highs and the chosen leaves. A three-coloring of
this auxiliary graph is enough. Discard the leaf colors. At each
chosen leaf both its temporary color and color four are available,
so we can color toward it. This is the [root lemma](SIGNED_CONTACTS.md#when-the-counts-cancel).
In fact we only need one representative with three high neighbors
in different triangles, as long as its piece uses a second contact
at each of these triangles. The [general form](../proofs/bk9-core/TriPairs.lean)
does not need connectivity.

Suppose the auxiliary graph has a vertex-minimal obstruction to
three-coloring. Write $p$ for the number of representatives in it
and $t$ for the number of triangles it meets. Every representative
retains all three neighbors by minimum degree. In each triangle
let $s$ be its number of retained ports and $i$ the number of
retained edges from those ports to representatives.

This is the density argument of [Choosing the fourth color first](PRIVATE_TRIPLES.md#2-a-small-dense-system-of-triples)
with one change. A single port can now survive, so count its
contribution separately. If the obstruction has $n$ vertices and
$e$ edges, then $n=p+\sum s$, $e=3p+\sum\binom{s}{2}$ and
$\sum i=3p$. Hence

$$
6(5n-3e)=\sum\big(30s-9s(s-1)-8i\big).
$$

| $s$ | Maximum $i$ | Minimum summand |
| --- | --- | --- |
| 1 | 3 | 6 |
| 2 | 4 | 10 |
| 3 | 4 | 4 |

Consequently $4t\le6(5n-3e)$. By
[Kostochka and Yancey, Theorem 4](https://arxiv.org/pdf/1209.1173#page=3),
$5n-3e\le2$. Indeed a smallest non-three-colorable subgraph is
four-critical and spans the vertex-minimal obstruction.
So $t\le3$ and $3p\le4t$ gives $p\le4$.

The highs alone are three-colorable. Each representative needs
three different triangles, so there are exactly three. Fix one
triangle, and independently rotate the colors on the other two
modulo three. Each representative forbids precisely the two shifts
making its three neighbors rainbow. Four representatives exclude
at most eight of the nine pairs of shifts. The remaining choice
leaves a color for every representative. $\square$

[Lean rotation argument](../proofs/bk9-core/TriFourRows.lean) ·
[Lean density calculation](../proofs/bk9-core/TriRowCost.lean)

## What remains

The full triangle case of Conjecture 12.1 remains open. In
particular these two sufficient conditions cannot simply be applied
piece by piece in a mixed graph. They use different global choices
of the high colors.

Under single contact, the [obstruction theorem](../proofs/bk9-core/TriTwo.lean)
forces a tiled piece meeting at least three triangles and violating
the strict counting inequality for some choices of the other
colors. The smallest example of the difficulty is a low edge whose
ends have the same three high neighbors on different triangles.
Here $b=6$ and each triangle can lose two permutations, so the
left side of the inequality can be 18 against 12. The second theorem
handles whole families of these edges.

Repeated contacts require another idea. Take two high triangles
and three disjoint low edges. Join the first endpoint of every
edge to the entire first triangle, and the other endpoint to the
entire second triangle. This 12-vertex graph is 3-connected. Each
low endpoint has to use the missing color on its triangle, so the
two missing colors must differ. It is four-colorable, but every
four-coloring uses all four colors on the highs. This strengthens
the earlier [cut-vertex example](SIGNED_CONTACTS.md#two-checks-on-the-method).
It is covered by the [common-neighbor reduction](TRIANGLE_SLIDES.md).
Neither example is a counterexample to the conjecture.

There is also a scope issue with the [reduction to 3-connected graphs](HIGH_CLIQUES.md#5-reduction-to-3-connected-graphs-argued-22-december-2026-1940-pst).
It preserves the family of disjoint high cliques. A high at the
separator becomes low in the factors, so a triangle can leave a
high edge. The reduction alone does not justify restricting a
minimal counterexample for triangles only to 3-connected graphs.

## Verification

From `proofs/bk9-core` with Mathlib and the replay tools installed,
run `lake env bash verify-ring.sh --replay`. The
[script](../proofs/bk9-core/verify-ring.sh) checks 24 declarations
in `Reopen.Door.Clear.Tri.Signed` and replays them with Lean's kernel,
Lean4Lean and Nanoda. `twoColor` and `obstruction` have no density input.
`sparseAux` proves the strict reverse density inequality for a hypothetical
auxiliary obstruction. `fourPerTriangle`, `backedColor` and `leafColor` use
`DensityFour` as a hypothesis. The published density theorem itself
is not formalized here. The two examples have a separate Python check.
