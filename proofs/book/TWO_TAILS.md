# Two arrows for a cycle

[Two places and a first return](CHASE_FIVE.md) · [The reduction](CUTS.md) · [Lean proof](TwoTails.lean) · [Brooks step](OneArrow.lean) · [Dependency audit](CompareAudit.lean)

Consider a 5-critical graph with degrees four and five. Call its vertices
*lows* and *highs*, respectively. Suppose the highs induce disjoint
triangles, and there is no separating pair.

**Theorem.** Some component of the lows is neither a cycle nor a tree
of four-cliques. Here a tree of four-cliques is built from disjoint
four-cliques by joining them with bridges.

In particular, **high triangles and low triangles alone are impossible**.
The argument allows repeated contacts and adjacent highs in the same
row. No five-edge cut hypothesis is needed.

## The question that led to the proof

Suppose we have coloured the highs. Each vertex of a low cycle sees two
highs. Write their colours in a row. If the cycle cannot be coloured,
every row must show the same two distinct colours. Indeed each list has
size at least two. If adjacent lists differ, start with a colour missing
from the next list and go around the other way. A list of size three
also suffices by colouring its vertex last.

We could spoil the common pair by choosing a high outside one row and
joining it to both members of the row. But a high has three low
neighbours. What if many cycles want to use the same high?

**Only the tails of the new edges need to be distinct.** This is the
point of the following form of Brooks' theorem.

### One arrow per vertex

Start with a disjoint union of cliques of order at most three. Allow
each vertex to draw at most one arrow to any other vertex. Forget directions
and ignore duplicate edges. The result is four-colourable.

For suppose it contains a 5-critical subgraph on $W$. The old edges on
$W$ number at most $|W|$, and at most $|W|$ arrows start there.
Minimum degree four forces equality throughout. The critical subgraph
is 4-regular, hence a five-clique by Brooks. But equality in the first
count means the old graph on $W$ is a union of triangles. Three does
not divide five. $\square$

[Lean](OneArrow.lean) counts incoming arrows directly. A vertex can
receive arbitrarily many.

### Reserve the tails

Assume all low components are cycles or trees of four-cliques. A contact
of a component is a high with a neighbour in it. Give each cycle two
tickets and each tree one. A ticket may take any contact of its component.

A cycle sends at least six edges to the highs. A tree of $b$ four-cliques
sends $4b-2(b-1)=2b+2$. Thus for any collection of tickets, the
components represented send at least three edges per ticket. No high
receives more than three. Hall's theorem gives all tickets distinct
contacts. Multiple incidences at a contact count in the inequality, but
the contact is chosen only once. [Lean](TwoTails.lean)

### Aim the arrows

Let $x,y$ be the contacts reserved for a cycle. Look at a row containing
$y$, now reading the vertices themselves.

* If the row is $y,z$ with $z\ne x$, draw $y\to x$ and $x\to z$.
  The colour of $x$ is missing from this row and present in another.
* If the row is $y,x$, take a third contact $z$. Draw $x\to z$ and
  $y\to z$. This time the colour of $z$ is missing from the row.

There is a third contact since deleting $x,y$ would otherwise separate
the cycle from a third high. Such a high exists in the triangle of $x$.
This is the only use of the separating-pair hypothesis.
[Lean](FourBrooks.lean)

For a tree, point its reserved contact at any other contact. There is
one since there are at least four edges out and one high takes at most
three. If colouring the tree fails, all its contacts must have the same
colour. For a single four-clique this follows from the lists. At a
bridge, both ends must be forced to the same colour on their respective
sides, or the colourings could be joined. Forbid that colour at both
ends and apply induction to the two blocked sides.
[Full argument](FourForest.lean)

Apply the one-arrow lemma to the highs. Every cycle now has two
different rows, and every tree has two differently coloured contacts.
Extend over the components independently. This contradicts criticality.
$\square$

## Where this leaves BK

The [two-bit proof](BIT_TRIANGLES.md) suggested reserving two choices
per component. The arrow proof can make those reservations before
choosing any colours. It also explains a limitation. A low component
consisting of a single edge has six exits, enough to buy two tails, but
each of its rows has **three** entries. The same construction to exclude
a colour from a row would cost three arrows. [Two tails for a low edge](LOW_EDGE_ARROWS.md)
shows how to use an identification or a comparison already forced by
the graph. The two-bit argument also applies to mixtures of edges and cycles.

In [Lean](TwoTails.lean), `Arrows.suppress` is the colouring theorem,
`no_mixture` and `no_cycles` are the critical consequences, and
`book_of_remaining` states a **conditional** reduction to the remaining
bounds. The general problem also includes other high cliques and more
general low components. We have not removed critical density from the
unconditional BK proof.
