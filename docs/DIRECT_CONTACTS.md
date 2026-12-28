# Three contacts land on a triangle

Work in a least counterexample to [Conjecture 12.1](HIGH_CLIQUES.md#2-the-conjecture).
Thus the graph is 5-critical, has maximum degree five, its degree-five
vertices (highs) induce disjoint cliques, and a vertex outside a high
four-clique has at most one neighbor in it. The degree-four vertices
are lows. We assume the conjecture for every smaller graph in the class.

> **Three contacts.** If an outside vertex $x$ has at least three
> neighbors in a connected set of lows, it has exactly three there,
> and they form a triangle $Q$.

This sharpens the [one-short theorem](ONE_SHORT.md), which found a
triangle somewhere in the set. The three other neighbors of the
vertices of $Q$ are distinct and all agree in color after deleting
$Q+x$. At least two are high. When the highs have no four-clique and $x$
is high, **the entire low component is the triangle**. We also prove
a simultaneous form of
[flexibility](EXPOSED_AGREEMENTS.md) below.

## Swap at a leaf

We use two earlier facts about least counterexamples.

* In a proper induced subgraph we can color any two distinct vertices
  differently if each has at most three neighbors left.
* Two nonadjacent vertices cannot have a connected triple in their
  common neighborhood. In particular there is no $K_5$ missing one
  edge. A $K_5$ itself is impossible by criticality.

For any connected set of lows, color the exterior with four colors.
Every vertex in the set sees distinct colors on its exterior neighbors.
Otherwise it has an extra color and we can finish by coloring toward it.
For the same reason, if the set is 2-connected the available lists
are identical. See [the list argument](ONE_SHORT.md#follow-one-color).

Grow a connected set to the third contact with $x$, then shrink it
to a minimal connected set $T$ with exactly three contacts. Every
noncut vertex of $T$ sees $x$. If $T$ has no cut vertex it has just
three vertices and is a triangle. Otherwise take two end blocks.
Their interiors are disjoint, each consisting of noncut vertices.
One has just one interior vertex, a leaf $y$.

In any coloring outside $T$, the vertex $x$ has at most two neighbors
there. Restore $y$. Its color is forced by its three exterior neighbors.
**We can now swap the colors of $x$ and $y$.** Indeed, before restoring
$y$, change the color of $x$. It must still differ from the colors of
the other two exterior neighbors of $y$. The only alternative is the
color we gave $y$, and its old color is available for $y$.

Put $B=T-y$. There are three edges from $x,y$ to $B$, two from $x$
and one from $y$. Every noncut vertex of $B$ meets one of these edges.
Indeed, if it misses $y$, removing it also leaves $T$ connected.
At a vertex $i$ of $B$ seeing just one of $x,y$, say $x$, the color
of $y$ is available. Otherwise swapping would repeat a color at $i$.

* If $B$ has no cut vertex, take such an $i$ seeing $x$ alone. The
  color of $y$ is available at $i$ and forbidden at the neighbor of $y$
  in $B$, contrary to identical lists.
* Otherwise one end block again has only one incidence with $x,y$
  in its interior. Its lone interior vertex $i$ is a leaf and sees
  just one of $x,y$. Restore $i$. Its unique available color is the
  color of the one it misses. Both now have at most three neighbors
  in the colored graph, contradicting flexibility.

Thus every minimal triple is a triangle. If there are four or more
contacts, shrink to a smallest connected set with at least four.
It has two distinct noncut vertices $i,j$. Removing either leaves
exactly three contacts, so both triples are triangles. Together with
$x$ this gives a $K_5$, possibly missing $ij$. Both are impossible.

## The color outside the four-clique

Each vertex of $Q$ has one neighbor besides $x$ and the other two
vertices of $Q$. Call these three neighbors the mates. They all have
the same color in every coloring outside $Q$. Indeed, each triangle
vertex sees the same pair of colors and one of those colors is on $x$.

No mate occurs twice. If a repeated mate were the only mate, it and
$x$ would see the same triangle. Otherwise take it and a different
mate. A vertex forced to agree with another must have at least three
neighbors left, since otherwise it can change color. Thus the repeated
mate is high and has just three neighbors left. Another low mate
contradicts flexibility, and another high mate contradicts the
[agreement theorem](AGREEMENT_ORE.md). Flexibility also excludes
two low mates.

Delete $x$ as well. It had at most two neighbors left, so we can
always restore it. Thus all three mates still agree. Each high mate
has **exactly four neighbors left**, since losing another one would
give the agreement theorem with a second high mate.

There is one further constraint. In every coloring outside $Q+x$,
**some remaining neighbor of $x$ has the common color of the mates**.
Otherwise give $x$ that color. Each vertex of $Q$ now sees a repeated
color. If $x$ is high, there are two candidates for this neighbor.
**Each candidate is sometimes the only one.** To see this, pick one
of them, say $p$, and color the graph with just $xp$ deleted. Now $x$
has the color of $p$ by criticality, and no other neighbor has that
color. Restrict to the exterior of $Q+x$. The mates still agree. The
triangle uses all three colors other than the color of $x$, so the
common color of the mates must be that of $x$. This proves the claim
for either choice of $p$.

## Where a further deletion could work

Choose two high mates $y,z$ and put $R=V(G)\setminus(Q+x)$.
There is a useful restriction on the four remaining neighbors of $y$
and likewise on those of $z$.

> No remaining neighbor of either high lies in a connected set of
> lows touching the deleted four-clique.

Add $yz$ in $R$ and take any critical subgraph $H$. By the
[saturation theorem](AGREEMENT_ORE.md#what-if-both-ends-have-four-neighbors-left),
$H$ contains every remaining neighbor of $y,z$. If $H$ contains any
original low, it contains all its original neighbors, since that low
needs four neighbors in $H$ and gained no edge. Follow a path of lows
to the deleted clique. Its last edge would put a deleted vertex in
$H$, a contradiction.

The same argument works for any agreeing pair of exposed highs,
with any deletion. In particular, trying to reach a second neighbor
by peeling lows from the deleted set cannot work in a least
counterexample.

## If a low and a high agree

Let $u$ be low and $v$ high. Delete any set of other vertices so that
both lose at least one neighbor. Suppose they agree in every coloring
of the remaining graph.

> Then $v$ belongs to a high four-clique and $u$ already sees another
> vertex of that clique.

Add $uv$ in the remaining graph and take a critical subgraph $H$.
It uses the edge. The vertex $u$ is low in $H$. Every high of $H$ is an old high,
and adjacencies among them are unchanged. Indeed, every high except
possibly $v$ keeps its whole star. Unless we have the asserted double
contact on a high four-clique, $H$ is in the class and hence 5-Ore.

If $H=K_5$, deleting $uv$ gives a forbidden common triangle. Otherwise
take a terminal triangle with two nonadjacent high tips. The tips
remain nonadjacent. If all six edges to the tips survive, the tips
have three common neighbors in the original graph, impossible for two
[nonadjacent highs](EXPOSED_AGREEMENTS.md#four-choices).

So $v$ is a tip and $u$ is on the triangle, say $uab$. Both $a,b$
are low in the original graph since they see both tips. Thus $uab$ is a
triangle of lows with the other high tip as common neighbor. Now $v$ is a mate of both $a$
and $b$ in the original graph, contradicting the no-repetition
argument above. This works even when the deleted set is disconnected
or contains highs.

If one of the three mates above is low, each of the
other two lies in a high four-clique already touched by the low mate.
The cliques are distinct since the two highs agree. This excludes a
low mate whenever there are no high four-cliques.

Now suppose all high cliques have size at most three and
$x$ is high. An edge from $Q$ to another low would give a low mate.
So if a high has three contacts in a low component, that **whole
component** is $Q$. Its other three neighbors are in three different
high cliques because they agree. None is adjacent to $x$, since
each has lost just one edge in deleting $Q+x$. Thus the six edges
out of $Q$ go to four different high cliques with multiplicities
$3,1,1,1$.

## Simultaneous inequalities

> Delete any nonempty set of vertices. On the vertices with at most
> three neighbors left, prescribe any matching. There is a single
> four-coloring separating the ends of every prescribed pair.

Add the matching. If a critical subgraph exists, every endpoint of a
new edge in it is low. Thus every high keeps its whole star and the
subgraph inherits the hypotheses. By minimality it is 5-Ore.

If it has a terminal triangle, both high tips still see all three
vertices. Losing a matching from the triangle leaves it connected.
This contradicts the common-neighborhood test. If it is $K_5$, take
any new edge. Its ends still see all three other vertices, which again
remain connected. This proves the assertion.

## Scope and verification

The conjecture remains open. The three contacts theorem supplies
a forced agreement with residual degrees $(4,4)$. The induction
[needs $(3,4)$](AGREEMENT_ORE.md#a-test-on-three-deletions).
[One more deletion](ONE_MORE_DELETION.md)
now makes this step when two disjoint connected sets with no edges
between them both reach all three mates and have remaining degrees
at most four. Existence of those sets remains open. We also need
to handle graphs where each high has at most two neighbors in each
low component.

Run `lake build LowSplit ForcedEdge` and then
`lake env bash verify-agreement.sh` in `proofs/bk9-core`.

* [Ends](../proofs/bk9-core/AgreementEnds.lean) and [Switch](../proofs/bk9-core/AgreementSwitch.lean) prove the leaf and swap lemmas.
* [Direct](../proofs/bk9-core/AgreementDirect.lean) and [Cap](../proofs/bk9-core/AgreementCap.lean) prove `Least.contactClique`.
* [Matching](../proofs/bk9-core/AgreementMatching.lean) proves `Least.simultaneous`.
* [Fan](../proofs/bk9-core/AgreementFan.lean) proves `Fan.once` and `Fan.agree`.
* [LowPort](../proofs/bk9-core/AgreementLowPort.lean) proves `Least.mixed` and `Least.lowPort`.
* [Trio](../proofs/bk9-core/AgreementTrio.lean) proves `Fan.cover` and `Least.trio`.
* [Choice](../proofs/bk9-core/AgreementChoice.lean) proves `Fan.choice` and the general separation `Witness.remote`.
* [Component](../proofs/bk9-core/AgreementComponent.lean) proves `Least.whole` when there is no high four-clique.
