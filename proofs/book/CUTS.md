# What a low vertex costs in a cut

[The transposition proof](AGREEMENT_CUT.md#brooks-and-cuts) now gives the mixed cut inequality and completion at equality for any number of colours.

[The permutation count](LowCuts.lean) · [The two children](CutChildren.lean) · [The reduction](CutBalance.lean)

We still need a direct proof of the [separating-pair statement](BALANCE.md).
Here is a way to work on graphs with stronger connectivity. The price
is a second, weaker inequality in which we drop the restriction on
contacts with high four-cliques.

Write $d$ for the number of lows minus the number of highs. In a
5-critical graph of maximum degree five these are the vertices of
degrees four and five, respectively.

**Sufficient problem.** Consider a 5-critical graph of order greater
than five and maximum degree five or less. Suppose the highs induce
disjoint cliques and there is no separating pair. We may assume the
following additional property.

> Partition the vertices into $A,B,X$, with $X$ consisting of lows.
> If neither $A$ nor $B$ is a clique of lows, then
> $$
> e(A,B)+|X|\ge 5.
> $$

In particular, separating two highs costs at least five, even if we
can delete low vertices as well as edges. Prove

* $d\le 5$ in this class, and
* $d\le 2$ if every vertex outside a four-clique of highs sees at
  most one of its members.

Both bounds follow from known critical density results. **The open
step here is to prove them directly.** What follows proves that these
two statements suffice for BK. The proof of the reduction uses no
critical density bound. [Counting the lows and removing the low fours](FOURS.md)
gives two partial bounds and a limitation of the cut method.

## One low in place of one edge

Start with any 5-critical graph. Allow adjacent vertices in $X$ and
impose no degree cap outside $X$. Suppose $A,B$ are nonempty. If
$e(A,B)+|X|\le 4$, we can put the vertices of $X$ back on the two
shores to obtain an ordinary four-edge cut. In particular the cost
was exactly four. This rules out every separating triple of lows.

Indeed, if some $x\in X$ sees at most one vertex on one shore, put
it on the other shore. This never increases the cost. Keep going.
If we use up $X$, the result follows by four-edge connectivity.
Otherwise each remaining low sees two vertices on each shore,
so the remaining lows are independent.

Four-color the shores separately. Of the 24 permutations of the
colors on $A$, each crossing edge rules out six. A remaining low
rules out at most four. To block that low, both pairs must have
distinct colors and the first pair must map onto the complement
of the second. There are only $2!2!$ ways to do that. Since at
least one low remains, fewer than 24 permutations are ruled out.
Now we can color the graph, a contradiction.

More generally, for independent $X$ with each member seeing both
shores, let $t$ count those split two and two. The same proof gives
$$
12+t\le 3(e(A,B)+|X|),
$$
since a three-to-one split rules out at most six permutations.

## Splitting a four-edge cut

By the [four-cut lemma](../bk9-core/Proof/FourCut.lean), we may
name the shores $A,B$ so that in every four-coloring of $A$ its
boundary vertices have the same color. In every four-coloring of
$B$ the other ends have four distinct colors. Write $T$ for those
four ends. Form the two children

* $F$ on $A\cup T$ by making $T$ a clique, and
* $K$ on $B\cup\{z\}$ by contracting $A$ to a vertex $z$.

The [contraction lemma](../bk9-core/Proof/CutContraction.lean)
gives criticality of $K$. The other child is also 5-critical.
Indeed, in a four-coloring of $F$ one member of $T$ would have
the common color of the opposite ends. Every old edge incident
with $A$ is indispensable. Delete it from the parent and four-color.
The coloring on $B$ still gives $T$ four distinct colors, so we
have colored $F$ minus that edge. Thus a critical subgraph of $F$
contains every edge touching $A$ and hence every vertex. Each
vertex of $T$ has degree four in $F$, so minimum degree forces
all six edges of the new clique as well.

The retained shores keep their degrees and adjacencies. All new
vertices are low. Thus both children inherit the degree cap and
the condition on adjacent highs. Neither has a separating pair.
Indeed, the [two tips of such a pair](../bk9-core/Proof/PairDegrees.lean)
would be high. Any path in the parent avoiding the two tips projects
to a walk avoiding them in the child. For $K$ collapse $A$ to $z$.
For $F$ send $B\setminus T$ to any one member of $T$ and fix all
other vertices. In both cases we can discard stationary steps.

## Why two bounds?

The children have five extra lows between them, so
$$
d(G)=d(F)+d(K)-5.
$$
When $|A|>1$ and $|B|>4$, both children are smaller and each has
more than five vertices. The two bounds of five give five for the
parent. If the parent satisfies the extra condition on high fours,
so does $F$, since each new low has just one neighbor in $A$.
The contracted vertex of $K$ might have several neighbors in a high
four. That is harmless. We get $d(G)\le 2+5-5=2$.

It remains to check the stopping condition. If no such split is
possible, any four-edge cut has either $|A|=1$ or $|B|=4$. In the
first case the singleton is low. In the second each vertex of $B$
has only one edge out, so minimum degree forces a four-clique of
lows. Every cut of cost at most four extends to one of these cuts,
as proved above. Thus one original shore was already a clique of
lows. This proves the additional property and completes the induction.

The Lean theorem `ThreeEdges.Cut.book_of_reduced` composes this
induction with the [separating-pair reduction](CoreBalance.lean)
and the shuffle. The [dependency audit](CompareAudit.lean) checks
the implication from `ReducedBalance`. The unconditional proof
still uses general critical density.
