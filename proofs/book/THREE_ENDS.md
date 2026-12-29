# Three vertices forced to agree

[First return](SHUFFLE.md#two-distinct-fixed-targets) · [Matching cut](MatchingCut.lean) · [Deletion theorem](DeletionCut.lean)

In a 5-critical graph, suppose a four-clique consists of degree-four
vertices. Its four edges to the rest of the graph go to $w,w,u,v$, with $w,u,v$ distinct. In every
4-coloring of the rest, $w,u,v$ must get the same color. Otherwise
the coloring extends over the four-clique.

Try adding $wu$. This makes the rest uncolorable, so take a critical
subgraph. Where did $v$ go? If it survived, can we change its color
when we delete $wu$?

These questions give a reduction for [Conjecture 12.1](manuscript/paper.tex).
Call a vertex of degree five *high* and one of degree four *low*.
The conjecture says a 5-critical graph of maximum degree at most
five is Ore if

1. the highs induce a disjoint union of cliques, and
2. each vertex outside a four-clique of highs has at most one
   neighbor in it.

**Theorem.** If a counterexample $K$ has a vertex $w$ such that
$K-w$ has a two-edge cut, there is a counterexample on at most
$|K|-4$ vertices. Thus every one-vertex deletion of a least
counterexample is 3-edge-connected.

When the two edges have distinct ends, we need only the two
hypotheses on the highs and criticality of $K$ with maximum degree
at most five. We can even drop the assumption that $K$ is non-Ore.
This is the case that applies to the immediate four-clique.

## Two facts about Ore graphs

In an Ore composition delete $xy$ from the edge child and split a
vertex of the other child into $x,y$. Call these the tips. With
maximum degree at most five, each tip retains at least three edges
from the edge child. The split vertex had at least four edges, so
each tip must take exactly two. Both become high. The affected
vertices in the children were low and every other degree is unchanged.

**A third low can change color.** Let $F$ be a 5-Ore graph of
maximum degree at most five and $pq$ an edge. In any 4-coloring of
$F-pq$ in which a third low $v$ has the color of $p,q$, a single
two-color interchange can separate $v$ from $p,q$.

Keep $pq$ in the picture as the unique monochromatic edge. We
prove a little more. At any low vertex off this edge we can
interchange two colors on a union of components avoiding the edge
and change the vertex's color. In a five-clique, interchange the
color of that vertex with another color occurring just once.

At the last join, compare the colors of the tips.

* **Equal.** Identifying the tips gives a coloring of the split
  child with at least one conflict, since the child needs five
  colors. Thus the unique conflict lies on the split side. In the
  edge child, restoring $xy$ gives just the conflict $xy$. For a
  low on the edge side use induction there, avoiding $x,y$. For
  a low on the split side use induction in the split child. If
  the identified vertex switches, switch the same colors throughout
  the edge side.
* **Different.** The conflict is on the edge side, since restoring
  $xy$ must leave a conflict. For a low there use induction, taking
  the same interchange throughout the split side if a tip changes.
  If both tips have colors involved in the interchange, the restored
  edge puts them in the same component.

  For a low on the split side, the four contacts of the tips there
  use all four colors. Otherwise the unsplit vertex could take a
  missing color. If the low has neither tip color, interchange the
  two colors missing from the tips throughout the split side, leaving
  the tips alone. If it has the color of $x$, change it by swapping
  that color with the other color missing from the two contacts of
  $x$. The color of $y$ occurs on one of those two contacts, so this
  swap again leaves the tips alone. Interchange $x,y$ for the other case.

The low being changed is never itself a tip. This proves the
[interchange lemma](OreThird.lean), with the lifting arguments in
[OreSwitch](OreSwitch.lean) and [OreRegions](OreRegions.lean).
The earlier [third-vertex lemma](../bk9-core/Proof/OreSeparation.lean)
allows arbitrary third vertices under a separation hypothesis on
proper subsets. We have no such hypothesis here.

**Eligible lows form a clique.** Suppose also that the highs of
$F$ induce disjoint cliques. Call a low eligible if its high
neighbors form a clique and include every high neighbor of each of
them. Then any two distinct eligible lows are adjacent. Also the
lows induce disjoint cliques.

For the second assertion, induct on the composition. No low is a
tip, and lows on opposite sides have no edges between them. For
the first, observe that eligibility descends into either child
since the child's highs are unchanged interior highs. It suffices
to show that all eligible lows lie on the same side.

If the edge child is a five-clique, each of its three remaining
lows sees both nonadjacent tips. Otherwise each tip sees a high in
the edge child by the [Ore contact lemma](OreContact.lean). A tip
cannot also see a high on the split side, since those two highs
would have to be adjacent. The contact lemma at the split vertex
therefore makes the split child a five-clique. Every low there
sees a tip but misses its high neighbor on the edge side. This
proves [the assertion](OreMarks.lean).

## Restoring one edge

Suppose the cut in $K-w$ is a matching $uz,vt$. By the
[two-cut lemma](TwoExits.lean), we can name the shores $S,B$ so
that $u,v\in S$, $z,t\in B$, and $w$ has three neighbors $N$ in
$S$ and two in $B$. All four ends miss $w$. The four-cut between
$S+w$ and $B$ forces $w,u,v$ to agree in every 4-coloring of
$S+w$. The ends in $B$ are all distinct, so $|B|\ge4$.

We may assume $N+u$ is not a clique. Indeed, if both $N+u$ and
$N+v$ were cliques, each vertex in $N$ would see the other two,
$w,u,v$. Then $N+w$ would be a high four-clique with three
contacts from $u$.

Add $wu$ to $K[S+w]$ and take a 5-critical subgraph $F$ on $U$.
The new edge is essential. The vertex $w$ is low in $F$ and keeps
all three neighbors in $N$, so $F\ne K_5$. At $u$, the new edge
uses the place vacated by $uz$. Every high in $F$ was high in $K$
and retains every old neighbor in $S$. Hence both conditions on
the highs pass to $F$. The only possible new contact with a high
four-clique is from $w$ to $u$. If $u$ belongs to that clique,
$w$ could not have seen any of its other members in $K$, since
$w,u$ were nonadjacent highs. See [PairCore](PairCore.lean) and
[PairMarks](PairMarks.lean).

We claim $F$ is non-Ore. Suppose otherwise.

**At most two highs drop.** Mark each vertex of $U-w$ that was
high in $K$ and is low in $F$. Each mark is eligible in $F$ by
transitivity on the original highs and retention of edges at the
surviving highs. Thus the marks form a clique.

Suppose three marks form a triangle $D$. One of them sees a high
$r$ in $F$ by the contact lemma. Then $D+r$ is a high four-clique
in $K$. Pick any vertex of $D$. It has a fourth neighbor $a$ in
$F$ outside $D+r$. If $a$ is high in $F$, it sees all of $D$ in
$K$ by transitivity. If low, it sees all of $D$ in $F$ since the
lows induce disjoint cliques. At most one of those edges is $wu$.
Either way $a$ has at least two contacts with $D+r$ in $K$.

**Nothing can be left out.** If $S-U$ is nonempty, it needs at
least four edges out in $K$. Only $vt$ can go to $B$, and $w$
kept all three neighbors. Every other edge out uses a distinct
mark, since a vertex of $U-w$ already spends at least four places
on $F$, counting $wu$ against $uz$. Two marks do not suffice.
Thus $U=S+w$. Any omitted old edge would have two marked ends,
but the marks are adjacent in $F$.

Now $F-wu=K[S+w]$, and $v$ is low in $F$ since it lost $vt$.
The interchange lemma separates $v$ from $w,u$, a contradiction.
Consequently $F$ is a smaller counterexample. This is
[PairCore.nonOre](PairReturn.lean) and [Boundary.matching](MatchingCut.lean).

## A repeated end

If the cut edges share an end $a$, then $w,a$ separate $K$.
Both shores have at least two vertices by the two-cut lemma.
The [critical pair decomposition](../bk9-core/Proof/CriticalSplit.lean)
gives two smaller critical children. In the edge child the tips
are low, and in the split child the identified vertex is low.
All highs are inherited. A high four-clique in the split child
cannot have seen either tip originally, since a high adjacent to
one member would see all four. Thus both hypotheses pass to both
children. At least one is non-Ore, and each has at least four
vertices fewer than $K$. This completes [the proof](DeletionCut.lean).

## Scope

At first return the [witness specialization](MatchingCut.lean)
requires no information on which ends release. In particular it
handles the immediate four-clique with two distinct fixed targets.
The added edge $wu$ is absent from the host at a return, since $w$
is high and retains all side edges. The [projection argument](FIXED_SUPPORT.md)
also rules out repairing both ends simultaneously in the immediate
case with releasing ends and a colourable old remainder. A smaller
counterexample to Conjecture 12.1 need not occur as a witness of
the chosen partition. Thus this descent alone does not exclude
the return in an arbitrary shuffle. The [audit](CompareAudit.lean)
checks independence from critical density for this argument.
The full BK proof still uses density.
