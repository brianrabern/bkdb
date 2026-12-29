# Two bits on the high triangles

[What the cut count misses](FOURS.md) · [The colouring theorem](BitColour.lean) · [Mixed triangles](BitMixed.lean)

Suppose the degree-five vertices induce disjoint triangles and the
degree-four vertices also induce disjoint triangles. Call them highs
and lows. The [examples from subdivided cubic graphs](FOURS.md#why-counting-can-still-fail)
have these properties, arbitrarily large excess and strong connectivity.
They are easy to colour because their three columns line up. What if we
rewire the edges between the two classes?

**Theorem.** Let $a$ count triangles with one low and two highs, and
$b$ triangles with two lows and one high. If the graph is 5-critical,
then
$$
                         2a+b\ge 6.
$$

In fact the construction below gives a four-colouring whenever
$2a+b<6$, without a connectivity assumption. It allows any number
of high and low triangles. It also works with some arbitrarily large
values of $b$.

## The idea

Colour the highs first. Each low has two high neighbours. Call their
colours a *row*. A low triangle fails to extend precisely when its
three rows all read the same pair of distinct colours. Indeed each
low has at least two colours left, and Hall's theorem fails precisely
when all three lists are the same pair.

Write the four colours as two bits. If the rows have different
numbers of first bits set, we are finished with this triangle.
Call the triangle *open* if the three counts agree. Choose a proper
colouring of the highs minimising the number of open triangles.

On each high triangle two vertices share a first bit. Their second
bits are opposite and can be switched together. The third vertex has
a switch of its own. Now **each of the paired vertices can change
its first bit**. It can take the unused fourth colour.

## Which contacts count?

For a low triangle $D$ call a high $x$ usable if

* it sees some but not all vertices of $D$, and
* in some row containing $x$, the other high is not adjacent to $x$.

Give each high $x$ a nonnegative integer cap $p(x)$, with
$p(x)+p(y)\le3$ on every high edge. Give $D$ the weight
$$
 w(D,x)=\min\{p(x),|N(x)\cap D|\}
$$
at a usable $x$, and zero elsewhere. Its deficit is
$\delta(D)=\max(0,6-\sum_x w(D,x))$.

**Claim.** If $\sum_D\delta(D)\le5$, all low triangles can be
coloured simultaneously.

**First bit.** Each switch carries total weight at most three from
the open triangles. For a single high this follows from its three
low neighbours. For a paired high $x$, changing its first bit closes
every open triangle in which it is usable. At least one row changes
and at least one stays fixed. It meets at most three low triangles,
so if it closed two it could open at most one. By minimality it is
usable in at most one open triangle. The two ends of a paired switch
therefore carry at most the sum of their caps. [Lean](BitLoad.lean)

**Second bit.** Any switch with positive weight at $D$ can settle
$D$ by prescribing its relation to at most one other switch. To see
this, take a usable $x$ and a row witnessing the second condition.

* If the two first bits in this row agree, make the second bits agree
  too. The switches are distinct because the highs are nonadjacent.
* Otherwise take a row missing $x$. For blocking to be possible it
  must have just one high with the first bit of $x$. Make its second
  bit different from that of $x$. If the switch is the same, the
  second bits are already opposite.

In either case the decision survives every setting of the remaining
switches. [Lean](BitRows.lean)

**Why they can all be settled.** Any $k$ open triangles together
carry at least $6k-5$ units. Since each switch carries at most three,
they use at least $2k-1$ switches. Add one dummy switch available to
everyone. By Hall's theorem we can reserve two distinct switches
per triangle, with disjoint reservations. Discard the dummy.

Start with the triangle that has only one reservation, if there is
one. Use a reserved switch to settle it. This fixes at most one
additional switch, whose value we may choose freely unless it was
fixed earlier. If it uses up a reservation of another triangle,
**do that triangle next**. There is never more than one unfinished
triangle with only one reservation. All others still have two.
This proves the claim. [Lean](BitRequests.lean)

## The mixed-triangle count

Set every cap to one. Before we discard contacts, each low triangle
has six. At a high with $k$ contacts, replacing $k$ by one loses
$k-1\le\binom{k}{2}$ when $k>0$. If $k=3$ we discard all three,
still paid for by $\binom{3}{2}$. The pairs counted this way are
precisely triangles with two lows. If $k=1$ or $2$ and the high is
unusable, all its contacts are in rows whose two highs are adjacent.
Each such row pays for at most two lost contacts. Thus
$$
6\le\sum_D\delta(D)\le 2a+b
$$
in a critical graph. [Lean](BitMixed.lean)

For a second consequence, suppose there are no triangles with just
one low, no high meets a whole low triangle, and at most one vertex
per high triangle meets any one low triangle twice. Here the last
condition means that **all** double contacts from a given high
triangle must be at the same vertex, even if we look at different
low triangles. Give that vertex cap two and its mates cap one.
Every deficit vanishes. [Lean](BitCycles.lean)

## Scope and remaining question

The [general theorem](BitColour.lean) works with two-connected low
components, including single edges, and high cliques of size at most
three with at most three low neighbours per high. A usable high must
miss some row and have a row containing none of its clique mates.
The proof uses the common-list lemma on each blocked component.
A repeated first bit in a row can be turned into a repeated colour.
A unique first bit must correspond to the same colour in every row.
These are the same two switch rules as above.

The [deficit theorem](BitDefect.lean) and [dependency audit](CompareAudit.lean)
give a density-free necessary condition for the [remaining BK
inequality](CUTS.md). The argument still leaves graphs with large
deficit, high fours and low components with cut vertices. It does
not establish the required bound on lows minus highs in general.
The unconditional book proof still uses critical density.
