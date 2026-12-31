# A release can pay only once

[The shuffle](SHUFFLE_TALK.md) · [The earlier common pair argument](COMMON_PAIR.md) · [The family bound in Lean](ExteriorCapacity.lean)

Can several replacements use the same way out? The individual cut inequalities allow
the same edge to be used over and over. But try drawing the returns one at a time, in any order.
Each new return has a private vertex, so it must cross from what we
have already drawn to something new. **At a vertex making that
crossing we have now drawn its entire exterior neighbourhood.** It
can never make such a crossing again.

We get two distinct releases per replacement in *each* common
exterior. The first return is the interesting one. It has no earlier
drawing to cross. Two highs take the place of the two crossings.

## Setting and result

Use the [offer](PrivateSides.lean) of [Which spare leaves last?](RIVAL_CUTS.md)
in a sink of a selected shuffle in a minimum BK counterexample.
On side $X$ we have a critical witness on $W$, a ready row of at
least three vertices including two highs of the witness, and a
permitted departure of one of them, $h$. Write $Q$ for the pool of
spares across the partition, $F$ for the fixed vertices of $X$.
The other vertices of $X$ are releases. An old exit is a side edge
from a release in $W$ to a vertex outside $W$.

Choose $S\subseteq X-\{h\}$. For each $i\in Q$ suppose the immediate
exchange of $h$ for $i$ admits a 5-critical witness $J_i$ on
$i\in T_i\subseteq S\cup\{i\}$. We call this a return. We allow all
such choices. High and low refer to degree five and four in the
particular witness. Its edges need not include every available edge.

Erase a nonempty connected set $D\subseteq S$ such that

* each vertex of $D$ has degree at most four in $G[S]$,
* no spare sees $D$, and
* no old exit has both ends in $S\setminus D$.

Call a component $U$ of $G[S\setminus D]$ an exterior if it misses
$W$ and has an edge to $D$.

**Theorem.** There is an exterior. In every exterior $U$,

$$
                 |U\setminus F|\ \ge\ 2|Q|.
$$

Every return has a private neighbour of its spare in $U$, two highs
in $U$ and two distinct releasing lows in $U$. For any particular
rival return, the two lows can be chosen in both supports, each with
a neighbour in $U$ outside the first support. The lows can depend on
the rival. For three spares the earlier bound required two releases
in one exterior. We now need six in each.

There is no colouring hypothesis on $S$. At a local minimum of the
number of inclusion-minimal uncolourable supports, take $S=X-\{h\}$
if $W$ itself is such a support. Each swap destroys $W$, so must
create a support containing the spare. Alternatively, if $h$ is
blank in a maximum partial colouring over the sink, take its coloured
set for $S$. See [minimum_exterior and blank_exterior](ExteriorMinimum.lean).
Both give the returns. Finding the erasure is a separate issue.

## Why the same components?

**A connected set of lows cannot separate a critical graph.**
More generally, let $H$ be vertex-minimal subject to failing to be
$k$-colourable. Suppose some connected set of vertices of degree $k$
separates $H$. Choose a smallest such set $D$ and take a leaf $v$
of a spanning tree of $D$ (or its only vertex). Putting back $v$
connects $H-D$, by minimality. Thus $v$ sees two components.
Colour $H-D$ and permute the colours on one component so that two
neighbours of $v$ agree. Colour $D$ greedily towards $v$ along the
tree. Every earlier vertex has an uncoloured neighbour and $v$ sees
a repeated colour. This proves [complement_connected](LowComplement.lean).

Now $J_i-i$ is connected. It contains at least four neighbours of
$i$, so it meets both $W$ and a private contact of $i$, meaning a
neighbour in $F\setminus W$. Indeed, among the five available
neighbours at least two are of each kind. Every path on the old
side between these sets uses an [old exit](RivalPassage.lean).
Thus $J_i$ meets $D$. At the first vertex reached it needs four
edges and has only four available. Propagating through $D$ forces
**all of $D$ and all its incident edges in $G[S]$** into every
return. See [rim](CommonRim.lean).

The component containing the private contact misses $W$ by the
same path argument. It attaches to $D$ since $J_i-i$ is connected.
Conversely every component attached to $D$ meets every return by
the forced edges. In $J_i-D$ it can reach $i$ only by a direct
edge to $i$, and the connected-low lemma says it must. In an
exterior the other end is fixed, since $i$ sees no old release
outside $W$. This proves [reaches](ExteriorReach.lean). Each such
contact is absent from every rival return by [fixed component
exclusion](SpareBarrier.lean). In particular it misses $D$.

## Drawing one more return

For a nonempty subfamily of spares let $M$ be the union of the
supports of all their returns. Count releases in $U\cap M$ whose
neighbours in $U$ are all in $M$. This count can only increase.

Add a fresh spare $j$ and take any of its returns. In $J_j-j$ cut
off $B=(U\cap T_j)\setminus M$. It contains a private contact of
$j$ and the other side contains $D$. There are at least two crossing
edges. Indeed, in $J_j$ take the cut at each side in turn, leaving
$j$ out of both sets. Each cut has size at least four. Together
they count the edges at $j$ once and the crossing edges twice,
so $8\le 5+2e$.

Orient the crossing edges into $B$. A tail $v$ lies in $U\cap M$,
since no edge from $D$ can enter $B$. Choose an earlier return
containing $v$. A fixed vertex shared by two witnesses keeps the
other witness's neighbour if still on the side, by the shuffle's
fixed-vertex lemma. Hence $v$ releases. It has five side neighbours
and needs four in that earlier witness. The head of this edge is
therefore its only missing neighbour in $U$. This proves three
things at once.

* The tails are distinct.
* Each is low in the earlier witness containing it.
* Each is newly counted when we add $j$.

For two specified witnesses the same argument with just the first
support for $M$ gives the [two releasing lows](ExteriorLows.lean).
For the family it proves [growth by two](ExteriorGrowth.lean).
Every high in the first witness already has all its side neighbours,
so two highs there start the induction at two. This gives the
[bound for every subfamily](ExteriorCapacity.lean).

## Why two highs to start?

We use two facts about a 5-critical graph $J$ of maximum degree five.
Let $D$ be a nonempty connected set of lows and $x$ a vertex outside it.

1. **An all-low component $B$ of $J-x-D$ forms a clique with a
   nonempty part of $D$.** Trim $D$ to a minimal connected set $E$
   containing all neighbours of $B$ in $D$. There is at least one
   since $J-x$ is connected. No vertex of $E$ cuts $B\cup E$,
   since we could discard any separated piece missing $B$.
   No vertex $v$ of $B$ cuts it either. Both tips of a separating
   pair [must be high](../bk9-core/Proof/PairDegrees.lean), so $J-x-v$ is connected,
   and excursions outside $B$ can be joined through $E$. Gallai's
   theorem now gives a clique or an odd cycle. Each vertex of $B$
   has at least three neighbours in the union. See [clique](LowShore.lean).
2. **If $x$ is low and misses $D$, at most one of its neighbours
   lies in all-low components of $J-x-D$ combined.** Suppose there
   are two, $z,y$. By the first fact $z$ sees $D$. Delete the
   connected low set $D\cup\{z,x\}$. The remainder is connected
   and contains $y$, so lies entirely in its low component.
   Then all of $J$ is low and Brooks gives $K_5$, impossible since
   $x$ misses $D$. See [thin](LowNeck.lean).

Fix $J=J_i$. The component of $J-i-D$ containing the private
contact in $U$ lies in $U$. It contains a high by the first fact,
since the contact misses $D$. Suppose $u$ is the only high in $U$.
It releases, so it misses $i$.

Grow $D$ through lows in $J-i$ to its full low component $C$.
In $J-C$ the vertex $u$ must reach $i$. The first step lands in
$B=(U\cap T_i)\setminus(C\cup\{u\})$. Thus $B$ is nonempty.
All its vertices are low and its only possible exits are to $i,u$,
since a low neighbour in $C$ would put the vertex in $C$.
We have a [separating pair](ExteriorPair.lean), with $D$ on the
other shore $A$.

At this pair the two critical children add the edge $iu$ on one
shore and identify the tips on the other. Each tip sends three
edges to the edge shore and two to the identification shore.
Interior degrees are preserved and the new terminals are low.
So the child on $B$ is all low, hence $K_5$ by Brooks. In particular
[$B$ is a clique and each tip sees at least two of it](LowChild.lean).

A rival misses the neighbours of $i$ in $B$ by privacy. It cannot
contain any other vertex of $B$, since that would cost two missing
neighbours. Now it cannot contain $u$ either for the same reason.
Thus [$u$ misses $D$](ExteriorFour.lean), whose neighbours are
compulsory.

In the child on $A$, put $E=A\cap U$. It is all low and within
$A$ can exit only through $D$. All neighbours of $u$ in $A$ lie in
$E$. If this child adds the edge, delete $i$ and $D$. The component
of $u$ lies in $E\cup\{u\}$ and is all low, so the first fact gives
an edge from $u$ to $D$. If it identifies the tips, the merged low
vertex misses $D$ and sees at least two vertices in $E$ via $u$,
contrary to the second fact. This [excludes both children](LowPair.lean)
and proves [two_highs](ExteriorTwo.lean).

## What remains

[Put any return last](UNSEEN.md) dispenses with the connected erasure
for a different bound, counting old exits and disagreements among
the returns. It also combines offers from different rows.

The argument excludes an undersized exterior, with no bound on the
order of the graph. It does not produce a connected erasure hitting
all old exits, or bound the supply of releases in a large exterior
from above. In particular the density theorem is still used in the
BK proof.
