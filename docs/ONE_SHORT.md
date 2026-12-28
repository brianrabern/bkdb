# One vertex a color short

Let $x$ be a vertex of a finite simple graph $G$. Give every vertex a
list of at least its degree many colors, except that $x$ may be **one
color short**.

> **Theorem.** If $x$ has at least three neighbors and $G-x$ is
> connected and triangle-free, the lists admit a proper coloring.

Triangles through $x$ are allowed. There is no upper bound on the degrees.
The result is sharp in several ways. For degree two take an odd cycle
with the same two colors everywhere and remove one color at $x$.
For the triangle restriction take $K_4$ with three colors and remove
one at $x$. For connectivity take two triangles meeting only at $x$,
give the other two vertices of each triangle the same pair of colors,
use disjoint pairs on the two triangles, and give $x$ any three of the
four colors. Each triangle excludes its entire pair at $x$.

Here is the reason three matters. A change in **one color** at just three
places in a blocked list assignment must pass through a triangle.

## Follow one color

Call an assignment on a connected graph *blocked* if each list has size
at least the degree and the graph cannot be colored from the lists.
Every list then has size exactly the degree. A longer list would let
us color toward its vertex.

Compare two blocked assignments. Fix a color $a$. Mark each vertex
where membership of $a$ in the list changes.

> If there are one or three marks, the graph contains a triangle.

Split at a cut vertex $v$ into two smaller connected sides meeting
only in $v$. For each assignment give $v$ on each side the colors of
its list that do not extend over that side. These two lists partition
the original list. Indeed, together they cover it. Each has size at
most the degree of $v$ on its side, by coloring toward $v$ if there
were more. The bounds add to the size of the original list.
Both assignments on both sides are again blocked.
[Lean proof of the splitting rule](../proofs/bk9-core/TriPalette.lean)

If $v$ was marked, exactly one copy is marked. If it was unmarked,
either neither copy is marked or both are, when $a$ changes sides.
So the total number of marks stays odd. Neither side can have more
than one extra mark. Choose the side with an odd number. It again has
one or three marks.

Continue until there is no cut vertex. A singleton has an empty list
in both assignments. Otherwise all lists within each assignment are
identical. To see this, if adjacent vertices have different lists,
choose a color at one that the other lacks. Delete the colored vertex
and remove its color from all its neighbors' lists. The remainder is
connected and the other vertex has a spare color. Thus every vertex
in the final graph is marked. There are three of them and they form a
triangle. This proves the claim.

## Make three marks

Grow a connected set $T$ in $G-x$ from one neighbor of $x$, adding
one vertex at a time until it contains exactly three neighbors.
First color the rest of $G-x$ toward $T$. Removing the colors just
used from the appropriate lists leaves degree lists or better in
$T+x$, with the possible one-color shortage at $x$.

Now $x$ has two choices, say $a,b$. Try each in turn. If both fail,
we have two blocked assignments on $T$. Each neighbor of $x$ in
$T$ had both colors available before the choice. Otherwise one choice
would leave that neighbor with a spare color. Thus the two assignments
differ in membership of $a$ exactly at these three neighbors. This
forces a triangle in $T$, a contradiction.

## A consequence for critical graphs

In a vertex-critical $(k+1)$-chromatic graph let $U$ be any connected
set of degree-$k$ vertices. If an outside vertex $x$ of degree at most
$k+1$ has three or more neighbors in $U$, then **$U$ contains a triangle**.

Indeed, color the exterior of $U+x$ with $k$ colors. The remaining
lists satisfy the theorem's size bounds. If $U$ were triangle-free
we could finish. No hypothesis on the other degrees is needed.

In [Conjecture 12.1](HIGH_CLIQUES.md#2-the-conjecture), every high
therefore has at most two neighbors in any connected triangle-free
set of lows, even inside a much larger low component. A high with
three contacts into a connected low set gives a triangle somewhere
in that set. The [common-neighborhood criterion](EXPOSED_AGREEMENTS.md)
needs more. It asks for two nonadjacent vertices with a path on three
vertices in their common neighborhood.

## What the three contacts look like (written proof)

The triangle conclusion in Lean has a further geometric consequence.
In the critical graph application, shrink $U$ to an inclusion-minimal
connected induced set $T$ containing at least three neighbors of $x$.
There are exactly three, by growing a connected set as above. Call
these the contacts. The theorem gives a triangle $Q$ in $T$.

**The graph on $T+x$ is a triangle with three paths from $x$, one to
each vertex of the triangle. The paths have the same parity.** A path
can be a single edge.

To see the shape, take $v$ in $Q$. Some contact must need $v$ to
reach $Q$. Otherwise the component of $T-v$ containing the other two
triangle vertices still contains all three contacts. Formally, for
each $v$ we have a contact whose every path to $Q$ contains $v$,
allowing a path of length zero. These three contacts are distinct,
since a path stopped at its first meeting with $Q$ contains just one
vertex of $Q$. Join each contact to its vertex by a shortest path,
stopping on arrival at $Q$. The paths are disjoint and there is no
edge between different paths except the triangle edges. Any other
intersection or edge would give a route to $Q$ avoiding one required
vertex. Their union is connected and contains all contacts, so it is
all of $T$. Add the three edges from $x$.

Color the exterior of $T+x$. Choose two colors $a,b$ available at $x$.
Try them both. Off the triangle every internal path vertex has a list
of size at least two before the trial. At the first step that list must
be exactly $\{a,b\}$. Otherwise one trial leaves a spare color and
we can finish. So the two trials force opposite colors at this vertex.
Remove it and repeat. At each step, the rest of $T$ stays connected,
so a spare color would still suffice. The colors arriving at the triangle
alternate along the three paths.

Each triangle vertex started with at least three colors. In each trial
it loses the arriving color, leaving identical two-element lists on
the triangle. Thus its initial list contained both $a$ and $b$.
Two different arriving colors in the same trial would leave different
lists, since one would contain $a$ and the other would lack it.
This proves the parity assertion.

### An agreement at the center for Conjecture 12.1 (written proof)

**Update.** In a least counterexample the [leaf swap](DIRECT_CONTACTS.md)
shows that all three paths are single edges and that there is no fourth
contact. It gives a direct Lean proof of the agreement below. The older
argument records what one can deduce from the path description.

Now take $k=4$ and assume a least counterexample. For each vertex of
$Q$ let $z_i$ be its unique neighbor off the paths and triangle. In
**every** coloring of the exterior of $T+x$ the three $z_i$ have the
same color. Indeed the initial lists on the triangle each omit just
the color of $z_i$, and deleting the same arriving color from all
three gave identical lists. The arriving color belonged to all three.

In fact the $z_i$ are distinct and at least two are high. Here are
the details, including the case of short paths.

* Suppose one vertex $z$ occurs twice. If $z$ is low, it sees all
  three triangle vertices by Gallai's theorem on the lows. Otherwise
  the four lows would induce a diamond. If $z$ is high and the third
  neighbor is a different high, their agreement gives the
  [three-deletion test](AGREEMENT_ORE.md) since $z$ lost two edges.
  If the third neighbor is a different low, both have degree at most
  three left, contradicting
  [flexibility](EXPOSED_AGREEMENTS.md#one-more-triangle).
* Thus a repetition would give one common neighbor $z$ of $Q$.
  Delete only $Q$. The lists on this low triangle must be identical
  pairs in any exterior coloring, so its three neighbors along the
  paths must agree, since each is paired with the color of $z$.
  If two or more paths have internal vertices, their last internal
  vertices are distinct lows with at most three neighbors left.
  If exactly one does, its last internal vertex and $x$ both have
  at most three neighbors left. Either case contradicts flexibility.
  If all paths are single edges, $z$ and $x$ see the same triangle.
  They cannot be adjacent since that gives a five-clique in a least
  counterexample. This contradicts the common-neighborhood criterion.
* With all $z_i$ distinct, two lows among them would again contradict
  flexibility on the exterior of $T+x$. Each high among them loses
  exactly one edge, since losing two would give the three-deletion
  test with another high.

Thus three contacts into a connected low set actually produce a pair
of agreeing highs. Both highs have four neighbors left. **We still
need a second deletion at one high that preserves the agreement.**
This lands
in the [saturated case](AGREEMENT_ORE.md#what-if-both-ends-have-four-neighbors-left).
The argument also leaves graphs where no vertex has three contacts
into any one low component.

## Lean

[AgreementParity.lean](../proofs/bk9-core/AgreementParity.lean)
proves the change-of-membership lemma as `Column.three`, the
three-neighbor step as `twoChoices`, the list theorem as `oneShort`,
and the critical graph form for arbitrary $k$ as `contactTriangle`.
The general path description above is a written argument.
[AgreementTrio](../proofs/bk9-core/AgreementTrio.lean) now proves
the agreement at the center for Conjecture 12.1 directly.
The list theorem is stated contrapositively. Failure produces a
three-clique away from $x$. Run `lake build LowSplit ForcedEdge`
then `lake env bash verify-agreement.sh` in `proofs/bk9-core`.
