# What must a cut remember about a coloring?

Delete an edge of a critical graph. In every coloring that remains,
its ends have the same color. We can put back the edge, or we can
put in a whole graph that requires those two colors to differ.
The second operation is the idea behind Ore composition.

What happens if we delete a whole cut? The names of the colors
on either side are immaterial. What matters is which ends have
the same color, and which of these agreements survive **all**
colorings of that side.

This note gives a cut theorem, its first two cases, and a consequence
for the degree-nine argument. [CutPalette.lean](../proofs/bk9-core/CutPalette.lean)
checks the rectangle lemma, the uniform choice of side, the graph
theorem with one extra edge, and the counting argument for replacing a
shore by at most two edges. The applications and the threshold case
below are paper proofs. Conjecture 12.1 remains open.

## One side supplies a color, the other supplies every color

Let $G$ be $(q+1)$-critical, $q\ge4$. Write $F$ for the edges
between nonempty shores $A,B$. Call an edge of $F$ a position.
Several positions may have the same end. Color the shores separately
with $q$ colors, writing $a_i,b_i$ for the two colors at position $i$.

**Rectangle lemma.** The two colorings cannot be joined by renaming
colors if and only if there are sets of colors $S,T$ with
$|S|+|T|>q$ such that every pair in $S\times T$ occurs on the cut.

Indeed a color $x$ on $A$ may be renamed to any color outside
$\{b_i:a_i=x\}$. Apply Hall's theorem to these lists. The colors
missing from the union of the lists indexed by $S$ form $T$.

A rectangle costs at least $|S||T|$ positions, hence at least $q$.
If both dimensions are at least two it costs at least $2q-2$, since
$(|S|-2)(|T|-2)\ge0$.

**Uniformity.** If $|F|<2q-2$, name the shores once so that in
*every* coloring of $A$ some color $c$ has the following property.
In *every* coloring of $B$, the positions with $a_i=c$ see all
$q$ colors on $B$.

Indeed every rectangle contains a full row or column. On the side
supplying one color, that color occurs at least $q$ times, so it is
unique and the shore uses fewer than $q$ boundary colors. On the
other side all $q$ occur. Fix either coloring and vary the other.
The roles cannot reverse. This is where we use the freedom to combine
**any** two shore colorings.

**Essential positions.** For every $i$ there are shore colorings
whose only agreement is at $i$. Restrict a coloring of $G-i$.
Thus no position can be discarded if the remaining positions would
still give a full row for every pair of colorings.

## The first two cut sizes

With $q$ positions this says that $A$ is monochromatic on the cut
and $B$ is rainbow. This is the classical Gallai–Toft result
[recorded as Theorem 2.6 by Stiebitz and Toft](https://arxiv.org/pdf/1603.09187#page=7).

**One extra edge.** With $q+1$ positions exactly one of the following
occurs, after naming the shores as above.

1. The ends on $A$ are always monochromatic. The ends on $B$ use all
   $q$ colors. Their repeated pair may vary.
2. There are two fixed positions $i,j$. On $B$ they always have
   the same color. The other $q-1$ positions use all the other colors
   exactly once. On $A$ the other $q-1$ positions always agree, and
   at least one of $i,j$ joins them. Each of $i,j$ can be the sole
   exception in some coloring.

To prove this, call a position exceptional if it can be the sole
exception on $A$. Deleting such a position leaves all colors on $B$
in **every** coloring, by uniformity. Hence each exceptional position
belongs to every repeated pair on $B$. There are at most two.
If there were just one, deleting it would leave a monochromatic
side and a rainbow side for every pair of colorings, contrary to
essentiality. This proves the assertion.

There is a useful distinction between the two cases. In the first
we can replace $A$ by one vertex. No two cut edges end at the same
vertex of $B$, since either of those edges would be dispensable.
In the second we can replace $B$ by a $K_q$, attaching $i,j$ at
one vertex and the remaining positions at different vertices.
Both operations preserve uncolorability and the bound $\Delta\le q+1$
when present. They need not decrease the order.

## The same Ore graph seen twice

Take disjoint fours $\{r,s,x,y\}$ and $\{v,b,c,d\}$. Add a vertex
$u$ adjacent to $r,s,b,c,d$, and join $v$ to $x,y$.

* Cut off the first four. Its neighbors $u,u,v,v$ must all agree.
  The second four together with $u$ is a five missing $uv$.
  This is the Ore composition of two fives.
* Cut off the second four instead. On the other side $u$ sees $r,s$,
  so its color is that of **exactly one** of $x,y$. In the order
  $ub,uc,ud,xv,yv$ the traces, up to separate color renamings, are

  | First shore | Second shore |
  | --- | --- |
  | 1 1 1 1 2 | 1 2 3 4 4 |
  | 1 1 1 2 1 | 1 2 3 4 4 |

Thus the second alternative really occurs. The equal pair on one
shore conceals a choice on the other.

## Why Brooks and Ore part company

At a separating pair $x,y$ the only information to transmit is
whether their colors agree. The two shores including the pair
must force opposite answers, since colorings giving the same answer
can be joined. The pair is nonadjacent, and there are just two
components off it by criticality. This is the Dirac–Gallai
decomposition [Theorem 2.3](https://arxiv.org/pdf/1603.09187#page=6).

On the equality side each of $x,y$ has at least $q-1$ neighbors,
or we could recolor it alone. On the other side together they have
at least $q$ incident edges by the rectangle lemma. Thus

$$
q\le 2(\Delta-q+1).
$$

For $\Delta\le q$ and $q\ge3$ this proves the connectivity step
in Brooks' theorem (the rectangle bound $|F|\ge q$ also holds for
$q=3$). A critical graph is connected and has no cut vertex by the
same gluing argument. If incomplete, take an induced path $xvy$.
Give $x,y$ one color. The remainder is connected, so color toward
$v$ in decreasing distance order. Every earlier vertex has a later
neighbor and $v$ sees a repeat. This proves Brooks for $q\ge3$.

At $\Delta\le q+1$ a separating pair is still impossible for $q>4$.
At $q=4$ equality forces three neighbors on the equality side and
two on the other at each end. The four positions on the other side
are rainbow, so the two neighborhoods there are disjoint. Adding
$xy$ on one side and identifying $x,y$ on the other restores the
two critical children, with low vertices at the join. This is the
split used in [the reduction of Conjecture 12.1](HIGH_CLIQUES.md#5-reduction-to-3-connected-graphs-argued-22-december-2026-1940-pst).

## Replacing a whole shore by two edges

Suppose $\Delta\le q+1$. Assume that on any proper induced subgraph
we may put in a star of one or two edges and still $q$-color, provided
that at each vertex the number of edges added is at most the number
lost. Then **every cut with at least two vertices on each side has
at least $2q-2$ edges**.

Choose a smallest such cut and suppose it has at most $2q-2$ edges.
A shore of size two already costs $2q-2$ by minimum degree. Set
that case aside. Moving any one vertex across cannot shrink the cut.
Thus each vertex has at most $(q+1)/2$ crossing edges.

Suppose a fixed coloring of $B$ uses all $q$ boundary colors.
For any coloring of $A$ the rectangle must be a full row with
one color on $A$. Indeed a full column would leave room for at most
$q-2$ other colors on $B$, and a rectangle with both dimensions at
least two would use the entire cut with fewer than $q$ colors on $B$.

Some color on $B$ appears only once. Let $x$ be the opposite end
of that edge. The full row must use the color of $x$. Consequently
**in every coloring of $A$, the color of $x$ must occur opposite
every color of this fixed coloring of $B$.**

Let $m$ be the number of cut edges at $x$. We can find a color on
$B$ missed by $x$ with at most $\min(m,2)$ positions.

* If $m=1$, take a second singleton. There are at least two.
* If $m\ge2$, at least $q-m$ colors are missed. If each had at
  least three positions we would have
  $|F|\ge m+3(q-m)=3q-2m\ge2q-1$.

Delete $B$ and join $x$ to the opposite ends in $A$ of those
positions, ignoring repetitions and existing edges. Each new edge is
paid for at both ends by a lost edge. A coloring would now avoid
the color of $x$ at every one of the required positions. Impossible.

Neither shore, therefore, can have a coloring using all $q$ boundary
colors. Uniformity proves the lower bound. This application needs
only colorability of proper induced subgraphs and uncolorability of
$G$, so vertex minimality suffices.

**BK at nine.** In a least counterexample as in
[the manuscript](../proofs/book/manuscript/paper.tex), take $q=8$.
The star condition follows from G2. A new nine would have to contain
the center and an old eight of which the center already sees at
least six. G2 permits at most one. We would therefore have
**at least fourteen edges across every cut with two or more vertices
on each side**. The number fourteen is the cost of two adjacent lows.
This is a conditional structural deduction within the BK proof.

## What happens at equality?

There is a little more information at $2q-2$. Under the same star
hypothesis, if both shores have order at least three, the preceding
proof excludes a coloring using all $q$ colors on either boundary.
The only possible rectangle is $2$ by $q-1$, up to transposition,
and every cell occurs once. The orientation is fixed since $q\ge4$.
Thus every coloring of $A$ uses two colors, each $q-1$ times.
Every coloring of $B$ partitions the positions into $q-1$ pairs,
each seeing both colors of **every** coloring of $A$.

In fact the $A$ ends are all distinct. Fix one pairing on $B$.
If an $A$ end $x$ occurs twice, choose a pair avoiding $x$.
Such a pair exists since $x$ occurs at most $(q+1)/2<q-1$ times.
Join $x$ to both ends of that pair in $A$. The same star argument
gives a contradiction.

No position can have two different partners as we vary the coloring
of $B$. Both partners would always have the same color on $A$, so
we could join them by one edge. Similarly, each fixed pair must come
from one actual vertex of $B$, or we could join its two ends in $B$.
There are $q-1$ such vertices, always differently colored.

For the least BK graph this identifies the shore itself. Replace $A$
by two adjacent vertices each joined to all seven of these $B$ ends.
Only one color would be left to share. The replacement is smaller and
respects the degrees, so it must contain a nine. Hence the seven
vertices form a clique. If anything remains in $B$ beyond this clique,
it has at most seven edges to the rest of the graph, contrary to the
eight-edge bound. Thus **a fourteen-edge cut cuts off either two
adjacent lows or a seven of lows**. In the latter case the fourteen
outside ends are distinct and are paired as above. All fourteen are
high. Indeed a low outside end would have degree seven after deletion
of the clique, leaving room to join it to both members of another pair.
The degree and G2 checks still hold, giving the same contradiction.

## What would a common theorem still have to explain?

The two-edge replacement works because the smaller graph stays in
the class being colored. In Conjecture 12.1 a single added edge can
put two old high cliques in the same component without making their
union a clique. There is a second difficulty. A high triangle has
nine outgoing edges. With four colors the first rectangle that is
not a row or column already costs six.

There is still an exact question at that larger scale. In a fixed
exterior coloring, write down the set of colors seen outside by each
member of a clique of size $s$ in a graph of maximum degree $q+1$.
Each set has size at most $q+2-s$. Hall says the clique fails to
extend exactly when

* all $s$ sets share at least $q+1-s$ colors, or
* some $s-1$ sets are identical and have size $q+2-s$.

Indeed a failing subfamily of $t$ lists requires $q+1-t$ common
forbidden colors, so $t\ge s-1$. For a high triangle the alternatives
are a common pair of colors or two equal triples. Criticality rules
out the same two vertices always having equal triples, since deleting
the third would still leave an obstruction.

The missing step is to understand **which demands can change together**
as the exterior coloring varies. A proof would have to force a split
or a coloring even when the choice of the offending rows changes.
The Ore example explains why simply fixing those rows can lose
information.

## Lean check

With the pinned Mathlib environment, run
`lake env lean CutPalette.lean` in `proofs/bk9-core`.
The principal results are `CutPalette.uniform`,
`CutPalette.cut_oneExtra` and `CutPalette.twoEdges`. The last
one takes the crossing-degree bound as input and produces the center
and the positions witnessing the conflict. Transferring the added
edges to a smaller graph and applying G2 are the paper argument above.
