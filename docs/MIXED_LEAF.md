# The fourth place and the third component

**Proposition.** In a least counterexample to [Conjecture 12.1](CONJECTURE_12_1.md),

1. some low vertex has at least three high neighbors, in at least two high cliques, and
2. the lows have at least three components.

These are paper deductions. The links identify the Lean lemmas used below.
The counting and the assembly of the cases have not been formalized.
There is no order bound or computer search in the argument.

Write $H,L$ for the highs and lows, $h,\ell$ for their orders, and
$r$ for the number of components of $G[L]$. All degrees called internal
below are in $G[L]$. A *leaf* has internal degree one. A low vertex
is *mixed* if its high neighbors meet two or more high cliques.
All high cliques below are entire components of $G[H]$.

## Counting leaves

Let $c=e(G[L])-\ell+r$ be the total cycle rank and put
$\delta=\sum_Q |Q|(4-|Q|)$, summing over the high cliques.
Count the edges between highs and lows from both ends. We get

$$
2h+\delta=\sum_Q |Q|(6-|Q|)=2\ell+2r-2c.
$$

By the [non-Ore density bound](../proofs/bk9-core/Proof/CriticalDensity.lean),
$\ell-h=9|V|-4|E|\le 2$. Hence

$$
\delta+2c\le 2r+4. \tag{1}
$$

Write $t$ for the number of tree components, counting singletons.
Since $c\ge r-t$, we have $\delta\le 2t+4$. Also $h$ is even by
the degree sum. Thus if one high clique is a triangle, another
clique has odd order, so $\delta\ge6$.

A leaf that is not mixed sees a whole high triangle. Indeed a high
four-clique permits only one contact. Two leaves cannot use the same
triangle. If adjacent they give a $K_5$, and otherwise they have a
connected triple of common neighbors, contrary to
[noOverlap](../proofs/bk9-core/AgreementCriterion.lean).
We use this same observation in the form that **no vertex outside
any four-clique sees three of its members**. For if it misses the
fourth, those two vertices have the other three as common neighbors.
[Lean](../proofs/bk9-core/AgreementCyclePacking.lean)

## Put the leaf in the fourth place

Suppose the first assertion fails. There is no isolated low, since
its four high neighbors could not all be in one high clique.
By the [static starting lemma](../proofs/bk9-core/AgreementStart.lean)
there is a leaf. All leaves see whole high triangles. If there are
$p$ high triangles, we have

$$
2t\le \#\text{leaves}\le p,\qquad 3p\le\delta\le 2t+4.
$$

As $p>0$ gives $\delta\ge6$, necessarily $t=1$, $p=2$ and
$\delta=6$. Equality holds throughout, including $c=r-1$.
The tree has exactly two leaves, so it is a path. Every other
component is unicyclic without leaves, hence a cycle. All high
cliques besides the two triangles are fours.

Let $y$ be one end of the path and $i$ its neighbor. Put $y$ in
the fourth place of the triangle it sees. We are going to color
$H\cup\{y\}$ first. It still induces disjoint cliques of order
at most four. There are at least three neighbors of $i$ in this
exterior, including $y$. By the observation above some other
neighbor $x$ is outside the enlarged clique.

Give $x$ and $y$ the same color. This will let us finish the path
by coloring toward $i$. Can we do it while giving every cycle
three distinct exterior colors?

Yes. Each cycle has at least six exterior edges, and each exterior
vertex has at most two edges into the union of the cycles. This is
clear for a high in a four-clique. Each triangle high has already
spent one of its three contacts on a path end, and $y$ sees no cycle.
Hall's theorem therefore lets us choose three distinct exterior
neighbors per cycle with all choices disjoint.

Make a bipartite multigraph with one edge per exterior vertex. Its
left end is the vertex's clique. Its right end is the cycle that
chose it, or a fresh private vertex if none did. The left degrees
are at most four and the right degrees at most three. We can include
$x,y$ in a matching covering every left vertex of degree four.
Indeed, their left ends are different, and $y$ has a private right
end. For any $k>0$ other left vertices of degree four, at least
$4k-2$ edges remain after excluding those two right ends. These
reach at least $k$ right vertices since $4k-2>3(k-1)$.

Use one color on the matching and edge-color the remainder with
three colors by König's theorem. The exterior is now properly
colored. On a blocked cycle all residual lists would be the same
two colors, impossible since three distinct exterior colors occur.
The repetition at $i$ finishes the path. This proves the first assertion.

The matching is the existing [private-edge argument](../proofs/bk9-core/Proof/PrivateEquality.lean)
from the book proof. The new move is to make a low leaf the private
edge. [Least.withCycles and Least.endWithCycles](../proofs/bk9-core/AgreementCyclePacking.lean)
allow an arbitrary number of cycles and a more general exceptional component.

### A useful form without a path

Call a pair of high neighbors in different cliques of one low
vertex a *request*. Giving them the same color solves its entire
component by the surplus-list argument.

Suppose all low components except $D$ are cycles.
Each high $v$ in a clique of order $s$ has $6-s$ low neighbors.
If it has at least $4-s$ neighbors in $D$, it has at most two on
the cycles. Suppose this holds for every high. Then in a least
counterexample **both endpoints of every request in $D$ have exactly
$4-s$ contacts there**, using each endpoint's own value of $s$.
In particular no request in $D$ can use a high four-clique.

Indeed, if an endpoint has more, it has at most one contact on
the cycles. Exclude it when choosing the triples. Any $k$ cycles
still have at least $6k-1$ incidences, hence at least $3k$ distinct
available neighbors. The excluded endpoint now has a private right
end, and the same matching argument works. This is the general
statement proved in Lean as `Least.withCycles`.

## Two requests

The lows are [disconnected](LOW_BRIDGES.md). Suppose there are
exactly two components $D,U$. Neither is a singleton by
[the isolated-low lemma](../proofs/bk9-core/AgreementIsolated.lean).
By the first assertion there is a mixed leaf in, say, $D$. Its three
high neighbors meet at most two cliques by the
[color budget](../proofs/bk9-core/AgreementBudget.lean).
Call them $a,b\in Q$ and $y\in Y$. Thus $2\le |Q|\le3$.

Any request in $D$ must conflict with every request in $U$.

Two requests conflict precisely when they use the **same two
cliques** and share **exactly one endpoint**. With different
clique pairs one can permute the colors of a clique used only
once. With the same clique pair equalities forming a matching
can be realized simultaneously, and identical requests need only
one equality. [Lean](../proofs/bk9-core/AgreementRequests.lean)

Apply this to $ay$ and $by$. Every request in $U$ must use $y$
and a member of $Q-\{a,b\}$. There is at most one such pair.
Thus $U$ has no mixed leaf. In particular, a member of $Y-\{y\}$
can occur in $U$ only at a vertex whose high neighbors all lie in $Y$.
[Lean](../proofs/bk9-core/AgreementForkSide.lean)

## What a single contact costs

We use two facts about a connected low component.

* If a coloring of the highs extends over the component, one color
  class certifies this. Holding that class fixed on its contacts
  suffices, however the other colors change.
  [One color](../proofs/bk9-core/AgreementOneColour.lean)
* In two colorings both blocked on the component, membership of a
  color cannot change at just one incident edge.
  [Single contact](../proofs/bk9-core/AgreementSignal.lean)
  Vertices without contacts can be ignored since they do not affect lists.

Take a coloring extending over $U$ by criticality and protect a
certifying class $X$. It must contain $y$. Otherwise at least one
of $a,b$ is outside $X$ too, and we can give that vertex and $y$
the same unprotected color, solving both components.

If $|Y|<4$ and $v\in Y-\{y\}$, **neither component sees $v$ just
once**. In the coloring above, change $v$ to an unused color of $Y$.
This preserves $X$, so both colorings are blocked on $D$. For the
other direction start with $a,y$ equal and make the same change.
Both colorings are blocked on $U$. In each direction apply the
single-contact lemma. [Least.noSplitPeer](../proofs/bk9-core/AgreementPeers.lean)

If $y$ has at most one contact in $U$, **every other member of
$Y$ touches $U$**. Suppose $v$ does not. If $y$ has no contact
either, swap $y,v$ in the coloring extending over $U$. The
certificate still works on its contacts but omits $y$, impossible.
If $y$ has one contact, give $y,v$ the colors of $a,b$ respectively,
then interchange them. Both assignments solve $D$. They disagree
on the presence of the color of $a$ at just one contact in $U$.
[Both cases in Lean](../proofs/bk9-core/AgreementPeers.lean)

## The four possible orders of $Y$

Recall the [contact bound](../proofs/bk9-core/AgreementCap.lean).
Three contacts of one high in a low component form a triangle and
there cannot be a fourth. In particular $y$ has at most two contacts
in $D$, since one is a leaf. If a high sees a low triangle, the
three remaining neighbors of its vertices include two nonadjacent
highs. Indeed [two are distinct highs](../proofs/bk9-core/AgreementTrio.lean)
and [they must agree](../proofs/bk9-core/AgreementFan.lean)
after deleting the triangle.

* **One.** Then $y$ has at least three contacts in $U$. The two
  nonadjacent highs just obtained both make requests with $y$.
  Both would have to belong to $Q$, impossible.
* **Two.** The contributions of $Q,Y$ give $\delta\ge7$, so
  (1) gives $c=0$. Thus $U$ is a tree with at least two leaves.
  These need two distinct high triangles in addition to the
  contribution of four from $Y$, contradicting (1).
* **Three.** Each $v\in Y-\{y\}$ has three low contacts. Since
  neither component sees it once, all three lie together. They
  cannot lie in $U$, since then the two nonadjacent highs just
  obtained would both have to be in $Y$. See
  [Least.forkSide](../proofs/bk9-core/AgreementForkSide.lean).
  Thus both peers see triangles in $D$. But $\delta\ge6$ gives
  $c\le1$. There is only one such triangle, so with the two
  adjacent peers we get a $K_5$.
* **Four.** The leaf uses one of $y$'s two low contacts, so all
  three peers touch $U$. Each such contact is at a vertex with
  only one high neighbor, hence internal degree three. These are
  three distinct vertices by the single-contact hypothesis.
  If $s$ is the number of leaves of $U$ and $c_U$ its cycle rank,
  the degree sum gives
  $$
  \sum_{v\in U,\ d_U(v)\ge3}(d_U(v)-2)=s-2+2c_U.
  $$
  If $s>0$ there is a high triangle, so $\delta\ge6$, $c_U\le1$
  and $s\le2$. If $s=0$ then $\delta\ge3$ from $Q$, so $c_U\le2$.
  Either way the sum is at most two. Contradiction.

This proves the second assertion. With three or more components,
two compatible requests need no longer finish the graph. The
[general protection lemma](../proofs/bk9-core/AgreementFrozen.lean)
reserves at most one color per other component. The unresolved
point is to keep enough choices available at the same time.
