# What a blocked low component tells us

In the [third-exit argument](THIRD_EXIT.md), two high triangles
can claim the same low component. What if we color the triangles
first and ask exactly what that component would need in order to
stop us?

Let $G$ be a finite simple graph of maximum degree at most five.
The highs (vertices of degree five) induce disjoint triangles.
The other vertices are low. A piece is a connected component of
the graph induced by the lows. We want a four-coloring.

Here are two useful conclusions.

* Color all the highs with three colors. **Every tree piece without
  a perfect matching extends**, whatever the coloring of the highs.
  This allows several neighbors in one high triangle.
* In the remaining pieces we can often choose a leaf to look after
  the whole piece. Several leaves may need the same high. A Brooks
  argument allows arbitrarily many such highs when they are far
  apart. A second argument allows them to be adjacent, even all in
  one triangle.

These are sufficient conditions at every order. The full triangle
case of Conjecture 12.1 is open.

## Follow one color

Give every high a color, properly, from a palette of four. At a low
vertex $x$ in a piece $U$, delete the colors of its high neighbors
from its list $L(x)$. Then $|L(x)|\ge d_U(x)$. If one inequality
is strict we can color greedily toward that vertex. Thus in a
blocked piece every low has degree four and sees distinct colors
on its high neighbors.

The following part of the degree-list argument is worth keeping.
Suppose $A,B$ split the piece at a cut vertex $v$. For each side
keep at $v$ just the colors in $L(v)$ that do **not** extend to
that side. These two lists cover $L(v)$, since a common extension
color would solve the piece. The first list has at most $d_A(v)$
colors by the same greedy argument, and similarly for the second.
Their bounds add up to $|L(v)|$. So the lists partition $L(v)$,
and each side with its new list is blocked.

Continue down to blocks, counting a bridge as a block. On a block
the lists must all be identical. Otherwise some adjacent vertices
have different lists. Give one a color unavailable at the other,
delete the first vertex and color toward the other in the connected
remainder. A blocked isolated vertex has empty list.

**Tiling.** For any given color, the vertices listing it are a
disjoint union of blocks. At a split, exactly one side inherits
the color if the cut vertex lists it. For a convenient necessary
test call a set *tiled* if it partitions into induced connected
sets of order at least two that stay connected on deleting any
one vertex. The parts need not be maximal. The empty set counts.
In a forest the only possible parts are edges.

**Fourth color test.** Choose any independent set $M$ of highs.
Use the fourth color precisely there among the highs. Fill in each
triangle with the first three colors. In a blocked piece no vertex
sees $M$ twice, and the vertices seeing no member of $M$ must be
tiled. Thus if every piece fails at least one of these two tests,
we are done. Taking $M$ empty gives the tree assertion above and,
more generally, allows us to ignore every untiled piece when using
three colors on the highs.

[Cut lists](../proofs/bk9-core/TriPalette.lean) ·
[Tiling and the fourth color](../proofs/bk9-core/TriTiles.lean)

## Use the same observation to count contacts

Give the vertices of $U$ integer weights summing to zero on each
nontrivial block. For a tree use $+1,-1$ on the two shores. For
each high $h$ put

$$
a_U(h)=\sum_{x\in U,\ x\sim h}w(x),\qquad W_U=\sum_{x\in U}w(x).
$$

In a blocked piece the weight of the vertices listing any one
color is zero, by the partition at the cut vertices. Every other
vertex sees that color exactly once among its high neighbors.
Consequently a blocking coloring $f$ must satisfy

$$
\sum_{h:\ f(h)=c}a_U(h)=W_U \qquad\text{for every color }c.
$$

This counts edges even when a high touches the piece several times.
For an unused color we get $W_U=0$. In particular the two shores
of a blocked tree must have equal size, a weaker test than the
perfect matching condition. The gain is in the other three equations.

Choose weights separately on each piece. Consider only tiled pieces
of total weight zero. For a family of these pieces look at a high
triangle $Q$. Ignore the pieces for which the three values of $a_U$
on $Q$ are equal. Charge one for each piece with three distinct
values, and two for each piece with exactly two distinct values.

**Permutation test.** If every nonempty subfamily admits a triangle
of positive charge less than six, the graph is four-colorable.

Indeed, remove the charged pieces and recursively break the equations
for all others. Permuting the three colors on $Q$ keeps all those
equations broken. Each removed piece needs a particular ordered triple
of contributions from $Q$ for its equations to hold. At most one or
two of the six permutations give it that triple, according to its
charge. One permutation works for all removed pieces at once.

The same argument works for any nonempty finite menu of proper color
assignments on each triangle, including assignments using four colors.
Charge the largest number of entries giving the same contribution
vector, and compare the sum with the menu size. With four colors one
must account for all pieces unless they are separately certified safe.

[Equation](../proofs/bk9-core/TriLoad.lean) ·
[Menus](../proofs/bk9-core/TriMenu.lean) ·
[Elimination](../proofs/bk9-core/TriStrip.lean) ·
[Six permutations](../proofs/bk9-core/TriSix.lean) ·
[Charges](../proofs/bk9-core/TriSigned.lean) ·
[Combined test](../proofs/bk9-core/TriTiles.lean)

## When the counts cancel

Suppose a low edge has the same three high neighbors at both ends.
The signed load is zero at every high, whatever weights we use.
What helps here is the simplest part of Brooks' argument. Make two
neighbors of one end agree.

Choose one vertex $x$ with three high neighbors in each tiled piece,
when possible. Call it a root. Such a vertex has at most one low
neighbor. Let $X$ be the set of roots and $F=G[H\cup X]$, where $H$
is the set of highs. The roots are independent.

**Root lemma.** If $F$ is three-colorable, $G$ is four-colorable.

Keep only the colors on $H$. At a root both its temporary color and
the fourth color are available. That is a surplus, so we can color
its entire piece. Untiled pieces extend automatically.

For example, if each high sees at most one root and no root sees a
whole high triangle, $F$ is subcubic and $K_4$-free. Brooks applies.
This handles any number of low edges with identical high neighbors
at both ends, together with arbitrary untiled pieces, provided no
such end sees a whole high triangle. A high has only three low
neighbors and spends two on each such edge.

[Root lemma and the subcubic case](../proofs/bk9-core/TriRoots.lean)

## Two ways to share a high

Call a high shared if it sees two or more roots. These are exactly
the vertices of $F$ of degree above three.

**Spacing lemma.** Suppose every edge of a finite simple graph lies
in at most one triangle. If the vertices of degree greater than
three are pairwise at distance at least four, the graph is
three-colorable. There is no bound on their degrees.

*Proof.* Take a vertex-minimal obstruction $S$ and delete the
exceptional vertices (the vertices of degree above three in the
original graph). They are independent, so some vertex remains.
Every remaining vertex had degree exactly three in $S$. Each has
lost at most one neighbor. By Gallai's low-vertex theorem each
remaining component is a Gallai tree of minimum degree at least two.

Take an end block $B$ attached at $v$. If the component is one
block choose $v$ arbitrarily. The block cannot be an edge or a
clique of order at least four. Thus it is a cycle and each vertex
other than $v$ has exactly one exceptional neighbor. Along the path
$B-v$ these neighbors must agree, since different ones would be at
distance at most three. If the path has at least three vertices,
two consecutive edges make two triangles sharing the edge from the
middle vertex to this common neighbor. If it has two vertices,
their edge lies in two triangles, one through $v$ and one through
that neighbor. Both are impossible. $\square$

Under single contact (each low meets each high triangle at most
once), the only triangles of $F$ are the original high triangles.
Thus it suffices that the shared highs be pairwise at distance at
least four **in $F$**. In particular one shared high never hurts.

[Spacing lemma and application](../proofs/bk9-core/TriSpacing.lean)

**Two-leaf lemma.** Let $k\ge3$. Give a connected graph with clique
number at most $k$ nonempty lists of size at least the degree. Suppose
the vertices with lists of size less than $k$ are independent. If
coloring fails, there are two distinct leaves with singleton lists.

*Proof.* All lists are tight and the graph is a Gallai tree by the
degree-list theorem. A one-vertex graph is colorable. In an end
block every vertex other than the attachment has degree less than
$k$, since the block is a clique of order at most $k$ or an odd
cycle. These vertices must be independent. So every end block is
an edge. A single block is impossible since then both ends would
have short lists. Take the leaves in two end blocks. $\square$

Now precolor **whole high triangles** in $F$ with three colors.
Include every triangle containing a shared high. Write $E$ for the
precolored set and $D=V(F)\setminus E$. Assume no root sees an
entire uncolored triangle. The remaining graph is subcubic and
$K_4$-free. Only the roots can lose colors, and they are independent.

* A root with three precolored neighbors must see a repetition.
* In each component of $F[D]$ with **at least two** roots having
  two or more precolored neighbors, it suffices to arrange **one**
  repetition at any one vertex of the component.

Indeed a repetition gives a surplus. Without a repetition the first
condition guarantees nonempty lists. The two-leaf lemma then says
a failure requires two vertices each seeing two precolored neighbors.
The second condition rules this out.

In particular under single contact, if **all shared highs lie in
one triangle**, precolor just that triangle. No root can see it
twice. This allows all three of its vertices to be shared. More
generally, the same argument works with any number of precolored
triangles if no root meets three of them and at most one root per
remaining component meets two.

[Two leaves and precoloring extension](../proofs/bk9-core/TriEnds.lean)

## How to make all the requested pairs agree

We can combine the two stages. In any tiled piece, instead of choosing
a root we may ask for two distinct precolored high neighbors of one
low vertex to agree. This also gives a surplus, even in a piece
without leaves. Choose roots in the other tiled pieces. Include
the requests from the two bullets above, choosing one pair for
each required repetition.

Each request joins two high triangles and specifies a vertex on
each. Repeated requests for the same pair need be made only once.
If the resulting multigraph on triangles is a forest, **all the
requests can be met at once**. Remove a leaf triangle, meet all
the other requests and permute colors on the leaf triangle to
meet the last one. A loop or two parallel edges count as a cycle.

The extension on $D$ preserves every agreement on $E$. Discard the
root colors and extend to the lows. This gives a four-coloring of
the original graph. The Lean theorem takes the pairs themselves,
so the same pair may help several pieces and also a component of
$F[D]$. It requires the stated degree, independence and clique
bounds on $D$, which can also be checked directly.

[Forest of agreements and combined theorem](../proofs/bk9-core/TriClusters.lean)

## Two checks on the method

**Sharing really occurs.** On four high triangles numbered consecutively
from 0 through 11 take three low edges whose ends have identical high
neighborhoods, respectively $\{0,3,6\}$, $\{1,4,9\}$ and $\{2,7,10\}$.
Add a fourth edge with neighborhoods $\{3,8,11\}$ and $\{5,7,11\}$,
and three isolated lows with neighborhoods given in the
[verification script](../research/blockers/signed_overlap.py).

The first three edges cancel every signed load. To eliminate all
three by the fourth color test alone, we would need at least two
marks in each of three disjoint triples, but we have only four
triangles. Choosing one root per edge necessarily reuses high 3 or
high 7. Either way exactly one high is shared, so the spacing lemma
settles the graph. The script checks all choices and a coloring.

**Three colors on the highs can be impossible.** Start with a
central high triangle. For each of its vertices $d$ add a private
high triangle $Q_d$. For each $a\in Q_d$ add a fresh low $K_4$,
join three of its vertices to $a$ and the fourth to $d$. These are
all the edges apart from the clique edges.

This 48-vertex graph satisfies single contact and has the prescribed
degrees. Each low clique forces $a$ and $d$ to have different colors.
Conversely, when their colors differ, give the fourth low vertex
the color of $a$ and use the other three colors on its mates.
So $Q_d$ has to use all three colors other than the color of $d$.
The graph is four-colorable, but the highs alone must use all four
colors in every extension to the whole graph.

Here each $d$ is a cut vertex. The example does not survive even
the connectivity requirement for a critical graph. It shows why
a proof restricted to three colors on the highs would have to use
more than the local degree and contact bounds.

## Status and verification

No argument yet guarantees roots or compatible pairs in every
critical graph. In particular, a low clique with only one high
neighbor per vertex offers neither kind of witness. Even when
pairs are available, forcing them around cycles can impose
incompatible colors on one triangle. A cycle of requests by itself
does not show that a coloring is impossible.

The Lean theorems are in `Reopen.Door.Clear.Tri.Signed`. The
application to forests of requests is `forestRoots`. The spacing
and two-leaf lemmas are `spacedBrooks` and `twoLeaves`. The tree
interpretation of tiling, the examples, and the deductions from
single contact to the auxiliary graph hypotheses above are given
in prose. There is no finite search assumption in the Lean results.

From `proofs/bk9-core` with Mathlib available, run
`lake env bash verify-signed.sh`. The
[script](../proofs/bk9-core/verify-signed.sh) builds from source
and reports the types and axioms of 25 results. With the project
replay tools installed, append `--replay` to check the export with
Lean's kernel, Lean4Lean and Nanoda.
