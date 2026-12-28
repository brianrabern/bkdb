# When an agreement forces an Ore separation

Take a graph $G$ as in [Conjecture 12.1](HIGH_CLIQUES.md#2-the-conjecture).
It is 5-critical, its maximum degree is at most five, its degree-five
vertices (the *highs*) induce disjoint cliques, and no outside vertex
sees two members of a high four-clique. All other vertices are *low*.

Suppose we color a proper induced subgraph $G[R]$. Two distinct highs
$x,y$ in $R$ **agree** if every four-coloring of $G[R]$ gives them
the same color. Criticality ensures that such colorings exist.
The following is an inductive step toward the conjecture.

> **Agreement theorem.** Assume the conjecture at all smaller orders.
> Suppose $x,y$ agree, and each has a neighbor outside $R$. If one
> of them has **two** neighbors outside $R$, then $G$ contains a
> triangle of lows with two common nonadjacent high neighbors.
> In particular $G$ has an Ore separation and is 5-Ore.

The two separating vertices need not be specified in advance.
The set deleted can include highs, lows, or both.
[Lean proves the theorem](../proofs/bk9-core/AgreementOre.lean).
The assumption about smaller orders is explicit. Below we also
describe what happens when **both** highs have lost just one neighbor.

## A test on three deletions

The conjecture is equivalent to the following assertion about colorings.

> In every graph of the class other than $K_5$, there are two distinct
> highs $x,y$ such that deleting two neighbors of $x$ and one of $y$
> leaves $x,y$ present and agreeing.

The neighbors of $x$ must be distinct. The neighbor of $y$ may be
one of them. We can always restore all other deleted vertices, since
an agreement persists on any larger colorable set.

To see necessity, a clustered 5-Ore graph of maximum degree five
other than $K_5$ has a [terminal triangle](STATIC_SHORT.md#lemma-g-in-three-paragraphs).
Its two tips have the same color whenever the triangle is present.
Each has two neighbors off the triangle. Delete two at one tip and
one at the other. Conversely, use the agreement theorem in a least
counterexample. [Lean equivalence](../proofs/bk9-core/AgreementTest.lean).

The test also recovers the reduction to 3-connected graphs. At a
separating pair the equality shore gives the agreement, and each tip
has two neighbors on the opposite shore, by the
[critical split](HIGH_CLIQUES.md#5-reduction-to-3-connected-graphs-argued-22-december-2026-1940-pst).

## Proof of the agreement theorem

Add $xy$ to $G[R]$ and take a critical subgraph $H$ of the resulting
uncolorable graph. It uses $xy$. We allow it to discard other edges.
We prove the slightly stronger statement that **if either endpoint
is low in $H$, then $G$ has a terminal triangle**. The stated degree
condition guarantees this, since adding an edge raises degree by one.

Say $x$ is low in $H$. Every high of $H$ is high in $G$. Adjacency
between such highs is unchanged. Indeed all except possibly $y$ keep
their whole star, and $x$ is low in $H$. The only possible new double
contact with a high four-clique would be from $x$ to $y$ and another
member of that clique. As $x$ is high in $G$, the latter edge would
force $xy$ in $G$. Thus $H$ satisfies the conjecture's hypotheses, so
it is 5-Ore by induction.

Here is the observation that lets us return to $G$. A triangle in $G$
with two distinct common high neighbors is terminal. The two highs
cannot be adjacent since that would give a $K_5$ with a high vertex in
a critical graph. Every triangle vertex must be low, since a high
adjacent to both would join them into one clique.

If $H=K_5$, apply this observation to the other three vertices and
$x,y$. Otherwise take a terminal triangle of $H$. If its triangle
and six edges to the tips survive, we are done. So suppose $G$ has
no terminal triangle. The missing edge $xy$ must hit the triangle.
The low endpoint $x$ cannot be a tip. If both ends were triangle
vertices, $x$ would be a high of $G$ adjacent to both tips, which
remain nonadjacent. This is impossible. Thus we have

* a triangle $x,a,b$ in $H$ with tips $y,v$,
* in $G$, the edge $xv$ and two adjacent lows $a,b$, each seeing
  $x,y,v$.

In particular $a,b$ have no further neighbors. In any four-coloring
of $G-\{a,b\}$, the colors of $x,y,v$ must be distinct, since otherwise
we can put back $a,b$.

### Look through the triangle once

In $H$, remove $x,a,b$ and identify $y,v$ to a low vertex $s$.
The resulting graph $F$ is again critical and 5-Ore. The four edges
at $s$ divide two apiece between $y$ and $v$, with distinct other
ends. All other degrees are unchanged. The highs still induce disjoint
cliques. Write $B$ for the vertices of $F-s$.

Both neighbors of $v$ in $B$ cannot be high in $G$. Each such high
would see $x$ because $xv$ is a high edge. But $x$ already sees
$v,a,b$ in $R$ and has at most four neighbors there.

We will delete vertices from $G-\{a,b\}$ and put them back in reverse
order. First delete $v$, which now has degree three. We claim that
we can delete four more vertices at degree at most three, including
both neighbors of $y$ in $B$ from the split.

1. If $F=K_5$, then $B$ is a four-clique. Delete a low neighbor of
   $v$ in it, then the other neighbor of $v$, which has lost two
   neighbors. Each remaining vertex of the four has now lost two.
2. Otherwise a terminal triangle of $F$ must contain $s$. If it
   avoided $s$, the triangle and its tips would survive in $G$.
   Write the triangle as $s,q,r$ with tips $i,j$. The vertices
   $q,r$ are low in $G$ since they see both nonadjacent highs
   $i,j$. At least one of $q,r$, say $q$, was attached to $v$.
   Otherwise both tips would be attached to $v$, contrary to
   their nonadjacency in the clustered high graph of $H$.
   Delete $q$, then $r$, then $i,j$, each of which has lost $q,r$.
   All four split neighbors have been removed.

Finally delete $x,y$. Color what is left by criticality of $G$.
Put back $x,y$ **in the same color**. This works because $x$ has
lost $a,b,v$ and $y$ has lost $a,b$ and its two split neighbors.
Together they see at most three colored neighbors. Restore the other
vertices greedily, ending with $v$. The equality $x=y$ in color
contradicts the requirement on $G-\{a,b\}$. This proves the claim.
The second case is needed for the stronger version where $x$ might
still have four neighbors in $R$.

To finish, contract a terminal triangle of $G$ by the same operation.
Its tips form a separating pair, and the contracted graph is critical.
The new low vertex cannot see a high four-clique. Either original tip
touching one would have to see all four, with only two places outside
the triangle. Thus the contracted graph is in the class. By induction
it is 5-Ore. Undoing the contraction is an Ore composition with $K_5$.

## What if both ends have four neighbors left?

Suppose $G$ is a least counterexample. Take **any** agreeing pair of
highs on $R$ each with at least one neighbor outside it, and take
**any** critical $H$ as above. We have proved that $x,y$ must both
be high in $H$. Hence each had exactly four neighbors left and
**all eight incidences are used**. Every other high in $H$ keeps
all its neighbors in $G$.

The highs in $H$ therefore induce disjoint cliques with just one
extra edge joining two of them. This edge cannot lie in a high triangle,
since a common high neighbor would force $xy$ in $G$. For the same
reason it cannot create a second contact on a high four-clique.

In fact **$H$ is non-Ore**. Its high graph has no induced four-cycle,
so the terminal triangle theorem applies if it is Ore. A terminal
triangle would survive intact in $G$, since $xy$ joins highs. The
alternative $K_5$ cannot have a degree-five vertex. Consequently
the highs of $H$ must fail the clique condition, by minimality of
$G$. At least one of $x,y$ has an old high neighbor in $H$.
That neighbor has lost no edge even in passing from $G$ to $H$.

In particular, two isolated highs cannot agree across a deletion
that costs each of them a neighbor. More generally, in an entire
class of agreeing high contacts, all but at most one must have
an old high neighbor with its whole neighborhood in $R$. Apply
the result to any two exceptions.

## Low components

The [boundary lemmas](../proofs/bk9-core/AgreementBoundary.lean) give
two further restrictions on a least counterexample.

* A four-clique component of the lows has **four distinct high
  contacts** in four different high cliques. All four outside colors
  must agree in every exterior coloring, by the common-list lemma.
  A repeated contact and any other contact would give the agreement
  theorem. A single contact used four times would complete a five.
* For a cycle component of the lows draw a simple graph on its high
  contacts. Join two highs if they are adjacent or if they see a
  common vertex of the cycle. Every neighbor of a high used twice
  or more is a **leaf** in this graph. Indeed all contacts use the
  same two colors around the cycle, with different colors across
  each link. A two-edge path with distinct ends starting at that
  repeated high would force an agreement.

Thus, for example, a component of this contact graph containing a
repeated high is a star, possibly a single edge. Repetitions of the
same row do not count as extra links.

## What is still missing

The [pairing argument](PAIR_CLOSURE.md) gives agreements of switches
relative to a coloring and a pairing. The test here needs one pair of
vertices agreeing **in color across all colorings** of a fixed deletion.
Choosing a new pair for each coloring does not give that quantifier
order. For instance a single low vertex left out of a critical graph
forces its four neighbors to have four different colors. Its paired
switches have to agree in pairs, but no two neighbor colors agree.
The existence of a deletion passing the test remains open.

## Lean

From `proofs/bk9-core` run

```sh
lake build LowSplit ForcedEdge
lake env bash verify-agreement.sh
```

The script builds the six files in a temporary directory and prints
the statements and axiom dependencies. The namespace is
`BK9.V3.Agreement`.

* [AgreementFrame](../proofs/bk9-core/AgreementFrame.lean) extracts the critical graph and proves inheritance when one end is low.
* [AgreementPeel](../proofs/bk9-core/AgreementPeel.lean) proves the greedy restoration with an equal pair.
* [AgreementOre](../proofs/bk9-core/AgreementOre.lean) proves `Patch.transfer`, `terminal`, `descend` and `forced_ore`.
* [AgreementTest](../proofs/bk9-core/AgreementTest.lean) proves `criterion` and the separating-pair implication.
* [AgreementBoundary](../proofs/bk9-core/AgreementBoundary.lean) proves `Least.connected`, `Least.separate`, `Least.fourDistinct` and `Least.star`.
* [AgreementBridge](../proofs/bk9-core/AgreementBridge.lean) proves `Least.witness` and the conclusions about every such witness, including `Witness.saturated`, `Witness.nonOre`, `Witness.single` and `Witness.neighbor`.
