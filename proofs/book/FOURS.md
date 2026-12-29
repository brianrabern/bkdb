# How much can the cuts tell us?

[The reduction](CUTS.md) · [Two counts](Excess.lean) · [Low fours](LowFours.lean) · [Dependency audit](CompareAudit.lean)

Let $G$ be a 5-critical graph of order greater than five with degrees
four and five. Write $L,H$ for its lows and highs, and put
$d=|L|-|H|$. Suppose the highs induce disjoint cliques. We want $d\le 5$,
and $d\le 2$ when every vertex outside a high four meets it at most once.
We may assume there is no separating pair and that any cut separating
two highs costs at least five, charging one per deleted low or cut edge.

There are two ways a large excess could arise. Many lows could have
their four neighbours among very few highs. Or the lows could use up
most of their degrees on one another. Counting works well in the first
case. For the second, we can dispose of all the low fours at once.
[Triangles](#why-counting-can-still-fail) illustrate what is missing.

## Counting from either end

Let $m=e(G[L])$ and let $q$ count **vertices** of the singleton and
four-vertex components of $G[H]$. If there is a low, then

$$
3d+q < 2m.
$$

In particular, a violation of the bound of two needs at least five
low edges. A violation of the bound of five needs at least ten.

**Proof.** Let $a$ count isolated highs and $b$ count two-vertex
components of $G[H]$. A high five is impossible by criticality. Counting
the edges between the two degree classes gives

$$
4|L|-2m=3|H|+2a+2b-(q-a).
$$

Take all the isolated highs and one end of each high edge component.
They are independent. By the [kernel inequality](../bk9-core/Proof/KernelBound.lean),
the number of edges from them to the lows is strictly less than
$|L|+2(a+b)$. Thus $5a+4b<|L|+2(a+b)$, or $3a+2b<|L|$.
Substitute. $\square$

If a few vertices cover many low edges, count from the other end.
For any nonempty independent $I\subseteq L$, put $X=L\setminus I$
and $s=\sum_{v\in H}\max(0,2-|N(v)\cap I|)$. Then

$$
2d+|L|+s<3|X|+e(I,X).
$$

Indeed, apply the same kernel inequality between $I$ and the highs
with more than two neighbours in $I$. Counting each remaining high
as contributing two gives $4|I|-e(I,X)+s<|I|+2|H|$.
For example, if at most a third of the lows have low neighbours,
take $I$ to be the isolated lows. Then $d<0$.

## Removing the low fours

[Colouring the crowded part first](REVERSE_HALL.md) now gives a separate
count on all the lows in fours, without the stronger cut hypothesis.

Let $P$ be the union of **all** four-cliques consisting of lows.

**Lemma.** Some high has at most one neighbour in $P$.

Since a high has at most three high neighbours, at least one of its
low neighbours lies outside $P$. In particular the lows cannot all
lie in low fours, no matter how many bridges join the fours.

**Proof.** We try to colour $G-P$ first. What would prevent extension?

1. **The shape.** Each component of $G[P]$ is a tree of disjoint
   four-cliques joined by bridges. In fact, a cut vertex has three
   neighbours together in one four and at most one neighbour left
   for the other side. Split off that bridge and repeat. No four
   straddles a bridge. A piece without a cut vertex is a clique or
   an odd cycle by the Gallai theorem for lows, hence a four.
   [Lean](LowFours.lean)

2. **The obstruction.** Call the outside ends of edges leaving a
   tree its contacts. If a colouring fails to extend over a tree,
   all its contacts have the same colour. To see this, give each
   vertex the list of colours still available. Each list has size
   at least the internal degree. In a single blocked four all four
   lists must be the same triple. For a bridge, each side can be
   coloured separately by greedy colouring towards its endpoint.
   If the two colourings can never be joined, both endpoints are
   forced to the same colour $k$. Forbid $k$ at each endpoint. Each
   side is now blocked and the list sizes still suffice for the
   smaller degrees. By induction all missing colours on either side
   equal $k$. [Lean](FourForest.lean)

3. **One edge per tree.** We want two differently coloured contacts
   per tree. Suppose every high sees at least two vertices of $P$.
   We can replace each tree by one edge between contacts while
   keeping the maximum degree at most four.

   Indeed, let $t$ edges leave a tree $D$. Then $t\ge4$. If an outside
   vertex $v$ receives $j$ of these edges, the cut around $D+v$ has
   size $t+\deg(v)-2j$. For a low $v$ this is at least four by
   criticality. For a high $v$ it is at least five by the cut
   hypothesis, since another high remains outside. There are at least
   two highs by Brooks' theorem and parity. Thus $2j\le t$.

   Split the exits into two bundles of at least two each, keeping
   coincident contacts together. A repeated contact can form one
   bundle on its own. If all are distinct, take any two.
   Give $v$ capacity $\lceil |N(v)\cap P|/2\rceil$. Hall's theorem
   lets us pick one contact per bundle within these capacities,
   since any $k$ bundles have at least $2k$ exits. Join each tree's
   two chosen contacts. Each high loses at least two edges and gets
   at most half back, rounded up. Each remaining low gets at most
   as many as it lost. [Lean](FourOffers.lean)

4. **Why Brooks suffices.** A five-clique in the resulting simple
   graph is a component. It contains a new edge $xy$ absent from
   $G$. This edge represents just one tree, since a duplicate would
   leave $x$ with degree at most three. The tree has a third contact
   $z$, since otherwise deleting $x,y$ separates it from the rest
   of the five. Replace $xy$ by $xz$. Do this once per five-clique.
   [Lean](FourBrooks.lean)

   The redirections might increase degrees. Suppose the repaired
   graph contains a 5-critical subgraph $W$. It meets at least one
   old five-clique, since away from all of them Brooks gives a
   four-colouring. It cannot lie entirely in one, since the removed
   edge is still missing. Each old five-clique met by $W$ therefore
   needs at least four edges of $W$ leaving it. All such edges are
   redirections from cliques met by $W$. If there are $b$ such
   cliques, they supply at most $b$ edges, counted at most twice.
   Thus $4b\le2b$, a contradiction. [Lean](RepairFive.lean)

The resulting four-colouring gives every tree two differently
coloured contacts. It extends over all the trees, contradicting
criticality. $\square$

## Why counting can still fail

Here is a family with arbitrarily large excess that passes the cut
and counting tests. It is **3-colourable**. This example shows why we
need to use criticality again. It is a pencil-and-paper example,
separate from the Lean reduction.

Take any connected bridgeless simple cubic graph $R$, for instance a prism.
Subdivide each edge once. Make three copies of this subdivision and
join each triple of corresponding vertices in a triangle. Call these
triangles rows and the three copies columns.

* For $n$ original vertices there are $3n$ highs and $9n/2$ lows.
  Both classes induce disjoint triangles. The excess is $3n/2$.
  Colour the original rows $1,2,3$ in column order and the
  subdivision rows $2,3,1$.
* Deleting two vertices leaves an intact column, and every remaining
  vertex can reach it in its own row.
* Consider a cut of cost at most four. If a high row splits, that
  costs two edges. Each column in which the ends of a base edge
  disagree costs at least one more unit along its subdivided path.
  These paths are edge-disjoint with distinct internal vertices.
  One split row alone therefore costs at least $2+3$. With two
  split rows the entire budget is spent, so all high rows would
  have to agree column by column, impossible for $n>2$.
  If no high row splits, separating high rows costs at least six
  since $R$ has no bridge. With all highs together, a shore of
  lows meeting two rows costs at least four just for its edges
  to highs. Equality requires exactly two lows, one in each row,
  leaving no budget to separate them from their row mates.
* Even the strict kernel count holds for **every** pair of subsets
  of lows and highs of sizes $a,b$ with $a+b>0$. The crossing count
  is at most $\min(2a,3b)<a+2b$. There are no low fours to suppress.

The smallest variant uses two base vertices joined by three parallel
edges. It gives a simple graph on 15 vertices with nine lows and six
highs. The only change to the argument comes when both high rows
split. They must agree column by column, forcing the subdivision
rows to split too, with no budget left for their crossing edges.

Thus one cannot finish by combining these numerical inequalities
with the stronger cuts alone. [Two bits on the high triangles](BIT_TRIANGLES.md)
uses the common lists of a blocked low triangle to handle arbitrary
rewirings with few mixed triangles.

## Exact status

[Excess.lean](Excess.lean) states the remaining implication as
`Remainder`. The theorem `book_of_remainder` checks that this implication
would suffice for BK. The [audit](CompareAudit.lean) checks the new
lemmas and the conditional reduction for dependence on the general
critical density results. The unconditional book proof still uses them.
