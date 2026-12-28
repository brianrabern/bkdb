# Paying for the ninth contact

A high triangle has nine contacts. Two new low components give us
only eight units of boundary. What happens when the blank has only
two ways out?

**Forbid one color at each exit.** This costs two moves, but it
keeps four contacts out of the search. The bill is at most seven.

The point of the argument is to force a third exit somewhere in
the search. It does not yet give a coloring. See
[Conjecture 12.1](HIGH_CLIQUES.md#2-the-conjecture) and the
[earlier triangle reductions](TRIANGLE_SLIDES.md).

## The theorem

Let $G$ be a finite simple $K_5$-free vertex-critical graph of
chromatic number five and maximum degree at most five. Suppose
the degree-five vertices (highs) induce disjoint triangles. The
other vertices (lows) have degree four. Start with **any** proper
four-coloring except for one low blank.

Slide the blank to a neighbor by copying its color and erasing it.
This is legal when that color occurs just once around the blank.
On entering a high triangle $Q$, let the blank move within $Q$
as long as we like. Count the different edges along which it
can leave $Q$ for a low, including the edge of return. Count an
edge just once, even if several sequences lead to it.

**Escape theorem.** From every start, ordinary slides can reach a
low blank $x$ next to a high triangle $Q$ such that one of the
following holds.

* $x$ sees all three vertices of $Q$ and all six remaining contacts
  have the color missing on $Q$. This is the [wall](TRIANGLE_SLIDES.md#the-blank-lemma).
* There is a choice of first edge from $x$ into $Q$ giving at
  least **four** departure edges.

If every outside vertex meets each triangle at most once, only
the second alternative is possible. With the same first slide
we can then reach **three different lows other than $x$**, on
separate runs. Each run leaves the coloring outside $Q+x$
unchanged except for the new blank.

Lean checks [escape and threeNew](../proofs/bk9-core/TriEscape.lean).
The first theorem allows both repeated contacts and arbitrary
edges among lows.

## Counting the departures

Every blank sees all four colors. At a low every neighbor can
donate. At a high there are exactly three donors, and the two
remaining neighbors agree in color.

Call the vertices of $Q$ ports. Once inside $Q$, let $p$ be the
number of ports the blank can visit without leaving. At least
one other port can donate at the first step, since the two
colored ports have different colors and cannot both be the
repeated pair. So $p$ is two or three. At a visited port, at
most $p-1$ donors are internal. Thus there are at least

$$p(4-p)$$

departure edges. For $p=2$ this is already four.

Suppose there are only three departures. All three ports are
visited and each has just one outside donor. Both other ports
can always donate. They carry the same pair of colors throughout
the internal slides. The three outside contacts of each port must
therefore use exactly the complementary pair, say $a,b$.
Conversely, when all three triples use this pair, only the
once-occurring color in each triple can donate. Call this a
*thin* entry. An example, with the port of entry listed first, is

$$ (a,b,b)\qquad (b,a,a)\qquad (a,b,b). $$

The first $a$ here is the color just copied into the old blank.
The complementary pair is common to the three ports. Which
color occurs once can differ by port.

## Why two ports are protected

Suppose the blank is at a low $x$ after leaving through port $i$
of a thin triangle. We can interchange the colors on the other
two ports $j,k$. Indeed all outside contacts avoid both colors.
The same holds at the start of the entry, by taking the return
edge as the departure.

If $x$ sees $j$ it must also see $k$, since the blank must still
see all four colors after the swap. Thus $x$ sees just $i$ or the
whole triangle. In the latter case, if every choice of first edge
is thin, the six other contacts avoid every color on $Q$. To see
this for one color, enter at a different port. The two colors
still on the triangle are absent at every outside contact other
than $x$. This gives the wall.

Assume from now on that **neither conclusion of the theorem is
reachable**. Every entry is thin. Every reachable low blank meets
each triangle at most once, even if the original graph has repeated
contacts elsewhere. At a reachable low blank adjacent to a port,
the other two contacts of that port agree. Indeed the color just
copied on entry is absent from both.

A swap of two ports stays legal along *any* sequence of ordinary
slides avoiding the two ports. Run both colorings in parallel.
At a low blank all neighbors can donate in either coloring.
A high blank seeing one swapped port sees both, so the multiset
of neighbor colors is unchanged. The copied colors agree since
we avoid the two ports. It follows that no low touching either
of these ports can become blank along such a sequence. Otherwise
it would have to see both. This protection works even through
other triangles.

## The restricted search

Use the initial coloring to mark positions. At a port swappable
with another port of its triangle, all outside contacts are colored
by swap protection. If those colors are
$a,b,b$ with $a\ne b$, mark the low colored $a$ and forbid copying
$b$ into it when it is blank. Impose all these rules simultaneously.
Call a triangle active if a high blank can reach it in this search.

**The repeated contacts cannot become blank.** Until the first
such event both still carry $b$, and the marked low cannot carry
$b$. But at that event the two other contacts would have to agree.
This also proves the assertion on revisits. A rule can cost us
a move only at an active triangle, by swap protection.

Consider the first time a low blank reaches any contact of an
active triangle $Q$, say at port $i$. No earlier move changed
any other contact or any high in $Q$. Try the slide into $i$,
ignoring the restrictions for this test. It is thin. Thus $j,k$
are swappable already in the initial coloring, and each has a
marked contact. Until a high of $Q$ is reached, the only possible
entry is through $i$. In particular $i$ was not itself swappable.

Take a shortest restricted route to a high of $Q$. We can pivot
from $i$ to either $j$ or $k$ and leave through its unique outside
donor. The restrictions apply only when leaving a low blank.
The two exits must therefore be the two marked lows.

## Two claims and a bill of seven

Let $S$ be the set of lows that can become blank in the restricted
search. Claim for each active triangle the components of $G[S]$
containing its two marked exits.

**All claims are disjoint.** For the two exits of one triangle,
after leaving by $j$ the other two ports can swap. A low path to
the exit at $k$ contradicts protection. For different triangles
$Q,R$, suppose the shortest time to a high of $Q$ is no larger
than that for $R$. Take that shortest route to $Q$, pivot and
leave by either marked exit. No high of $R$ has been visited,
so neither mark of $R$ can be reached even along a low path.
The low paths used for this comparison need not obey the extra
restrictions. The assumption about all reachable blanks applies
to ordinary slides.

Each component $D$ of $G[S]$ has boundary

$$b(D)=\sum_{x\in D}(4-d_D(x))\ge4$$

by Gallai's low-vertex theorem and the
[boundary lemma](LOW_SLIDES.md#the-reduction). In particular the
bound holds for the pieces left when a low edge is blocked.
If $q$ triangles are active, the claims give total boundary at
least $8q$.

For the reverse inequality, choose a run ending at each $x\in S$.
The four neighbor colors at $x$ are distinct. A neighbor outside
$S$ either gives an allowed move to a high in an active triangle
or has a color forbidden by a mark. Charge the former to the
high contact and the latter to one mark forbidding that color.
An allowed move to another low would put that low in $S$.

An active triangle has at most three reached contacts at its
entry port and at most one on each other port. Each of its
two marks costs at most one move, because its forbidden color
occurs only once around the blank. Thus

$$8q\le\sum_D b(D)\le(3+1+1+2)q=7q.$$

This forces $q=0$, impossible since $S$ contains the starting
blank and its component has boundary at least four. This proves
the theorem.

## The remaining problem

**Update.** [Four departures force ten boundary edges](THIRD_EXIT.md)
counts the exits together, including the return, and forces a second
distinct triangle admitting four departures under single contact.

At a fourth departure the two protected ports need no longer
exist. Even with single contact we have proved that three other
low vertices are available, without proving that their components
can be claimed separately. With repeated contacts, different
departure edges can lead to the same low. A common neighbor also
permits the wall. The full triangle case remains open.

## Verification

From `proofs/bk9-core`, run `lake env bash verify-nine.sh --replay`
with the pinned Lean toolchain and Mathlib available. The
[script](../proofs/bk9-core/verify-nine.sh) builds in a fresh
directory, prints the statements and axioms and replays the
exports with Lean, Lean4Lean and Nanoda.

* [TriTour](../proofs/bk9-core/TriTour.lean) and [TriNinth](../proofs/bk9-core/TriNinth.lean) count departures and characterize equality.
* [TriTransport](../proofs/bk9-core/TriTransport.lean) and [TriSplit](../proofs/bk9-core/TriSplit.lean) transport swaps and separate exits.
* [TriGuard](../proofs/bk9-core/TriGuard.lean) and [TriFirst](../proofs/bk9-core/TriFirst.lean) protect repeated contacts and identify the two marks.
* [TriClaim](../proofs/bk9-core/TriClaim.lean), [TriPrice](../proofs/bk9-core/TriPrice.lean) and [TriBalance](../proofs/bk9-core/TriBalance.lean) prove disjointness and both inequalities.
* [TriEscape](../proofs/bk9-core/TriEscape.lean) proves the graph theorems.
