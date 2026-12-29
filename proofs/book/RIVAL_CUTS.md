# Which spare leaves last?

[The two cuts](SHUFFLE.md) · [Watch the mate](ROOTED_CUT.md) · [The exchange rules](PERSISTENCE.md) · [Two exits force four](TWO_NEUTRAL.md)

Suppose we could replace $x$ by either $w$ or $q$. If a return needs
two edges out of the old witness, can the two returns use the same
edges? Start by asking where $w$ and $q$ themselves attach.

Work on side $X$ at a position $s$ in a sink of the shuffle. Every
reachable position has a walk home. Write $F$ for the fixed vertices
of $X$, those which do not release. This set stays the same throughout
the sink. A high has degree five in its witness, and every side
neighbour of a high belongs to that witness. Let $J$ be a 5-critical witness on $W\subseteq X$.

Take a [ready row](Qualification.lean) of $p\ge3$ releases here with
$p-1$ spares across. Suppose $x,y$ are distinct members high in $J$,
and $x$ can move (it has no detachable four, or $|W|=9$).
Call each of these spares an **offer** for $W$.

**Separation.** Each offer $q$ has at least two neighbours in
$F\setminus W$. No path in $G[F]$ joins such a neighbour of $q$ to
such a neighbour of a different offer $w$. The offers may even come
from different rows and different witnesses at $s$, with each
neighbour taken outside its own witness.

Thus a row of three as above needs at least two fixed components
outside $W$, and a row of four needs at least three. Even restoring
the fixed vertices of $W$ cannot join them. The two neighbours of a
single spare may be in the same component.

## The last departure

Here is the whole argument once we have the following observation.

> While $q$ is across, every witness misses the entire fixed component
> of each neighbour of $q$ in $F\setminus W$.

In particular, at $s$ each such component misses $W$ itself.
Bring $w$ here by one of its offered moves and walk home. Consider
the last departure of either $w$ or $q$. Just before it the other
is already across. A departing vertex is high, so its witness
contains **every** neighbour on this side. A fixed path joining
their exterior contacts would therefore put a vertex of a forbidden
component in that witness. This proves separation.

More generally write $w\to q$ if $w\ne q$ and some fixed neighbour
of $w$ is absent from every witness whenever $q$ is across. Among
vertices across at $s$ which can visit this side, these arrows are
acyclic. In any nonempty subfamily, bring one member here and look
at the last departure from the subfamily. It has no outgoing arrow
within it. See [last_departure](LastSpare.lean).

## Why a whole component is forbidden

First, suppose $q$ is across and a present member $i$ of its exchange
domain misses a fixed neighbour $z$ of $q$. The trial $i\to q$ excludes
$z$ from every current witness. Otherwise the trial test would force
$i$ to see $z$.

Could a witness meet the fixed component of $z$ elsewhere? Follow a
simple fixed path from the witness to $z$. At the last witness vertex
$v$ the path enters a counted tree attached to $v$ by just one edge.
This is the [missed-neighbour lemma](Pendant.lean). The tree contains
only fixed vertices by the [two-contact lemma](ShoreCapacity.lean).
It is closed on deleting $v$, so contains $z$. Now take a position
with $q$ here and a walk from there to the current position. By
[fixed_trace](FixedTrace.lean) the tree was already closed after
deleting $v$ there. The edge $zq$ puts the release $q$ inside a set
of fixed vertices, a contradiction. This proves the
[component exclusion](SpareBarrier.lean) even for paths which have
never occurred in a witness.

We still need a member $i$ missing $z$ after arbitrary moves.
Originally both $x$ and $y$ miss $z$, since both highs use all their
side edges in $W$. [Follow the row](FollowRow.lean), including any
new arrivals. At least three members are still here. If all see $z$,
then they and $q$ give four vertices universal in the carrier $D$
and adjacent to $z$. We have $z\notin D$ since it misses both
original highs. By the [universal triangle bound](../bk9-core/Proof/Four.lean),
$|D\cup\{z\}|\le8$. But $D$ contains the original row and its common
opposite four, a clique of size at least seven. Thus $D$ is a seven.
Now $z$ has at least four and at most five neighbours in this seven,
contrary to the [clique lemma](../bk9-core/Proof/DoubleRepeat.lean).
This proves the observation.

Finally, after $x\to q$, the new release $q$ has five side neighbours.
The trial confines its contacts in $W-x$ to the five old neighbours
of $x$. At least two of these are missed by every spare, by
[qualification](Qualification.lean) and [exclusion](BoardMoves.lean).
The trial preserves adjacency to each old release other than $x$.
Such a release seen by $q$ would have been seen by $x$, putting it
in $W$. So the two or more contacts outside $W$ are fixed. See [Offer.two_outside,
Offer.private_component and Ready.separated_outside](PrivateSides.lean).

## Compare the cuts before moving

The next test works for any set $Q$ of spares in a common exchange
domain with the two highs $x,y$ as above. It does not require three
row members. For each spare $q$ take $B_q\subseteq F\setminus W$
with each component of $G[B_q]$ touching $q$. One can take all
components of $G[F\setminus W]$ touching $q$.

Choose a common 4-colourable region $y\in A\subseteq W-x$ in which
every spare has at most three neighbours. Optionally set aside
$M\subseteq (F\cap W)\setminus A$. For each $w\in Q$, every component
of $G[M]$ must contain a neighbour of $x$ missed by $w$ or by $y$.
Taking $M$ empty always works.

Count exits from releases of $A$ to $X\setminus W$ in the original
position. Let $n$ count those landing outside every $B_q$ and $e_w$
those landing in $B_w$ alone. Put $d=e_G(A,W\setminus(A\cup M\cup\{x\}))$.
Then
$$
  2\le d+n+e_w \quad(w\in Q),\qquad
  2|Q|\le |Q|(d+n)+\sum_{w\in Q} e_w .
$$

Indeed, after $x\to w$ stop at the first move whose witness meets $A$.
Until then the release $y$ stays here. Every unused spare stays across,
since bringing one here would require a departing high adjacent to $y$.
And $y$ misses all the exterior contacts of those spares. The component
exclusion therefore lets us delete their $B_q$ in addition to $M$
in the [cut at the mate](ROOTED_CUT.md). In the returning witness,
the cuts at its part in $A$ and its part outside $A+w$ need eight
edges in total, of which $w$ can supply at most five. At least two
cross between the parts. The original capacity bound now gives the
first inequality. Sum over $w$ for the second.
See [Domain.rival_cut and Domain.family_cut](RivalCuts.lean).

For instance, with three spares and $d=n=0$ we need six distinct
exit edges. With $d+n=1$ we need at least one private exit per spare.

## What if the returns share a target?

Consider a first return to $W-x$ after $x\to w$ with exactly two
crossing edges after deleting $w$, ending at distinct fixed vertices
$z,a$. Suppose a return after $x\to q$ for another spare uses $z$
anywhere in its witness. Then the first return gives a **strictly
smaller obstruction to Conjecture 12.1**.

Indeed, by [the fixed-target reduction](ExitReduction.lean) the other
possibility is a four-clique of fixed vertices outside $W$ containing
$z,a$ and two neighbours of $w$. But $w$ is still across at the rival
return, since the side neighbourhood of the stationary mate has stayed
unchanged since $x\to q$. The observation forbids the whole four-clique.
The rival need not have a two-edge cut. The smaller graph has fewer
vertices than the returning witness. It is non-Ore by
[Obstruction.nonOre](BoundaryReduction.lean). See
[Offer.smaller_of_rival](SharedTarget.lean).

## Can the same two edges serve every replacement?

Two exits outside all the $B_q$ can pay every numerical cut when
$d=0$. But if these are the only exits of $W$, we can replay the
intervening moves with a different spare. At first contact the
returning support must then contain an actual witness with at least
four exits, provided $G[W-x]$ is 4-colourable. Otherwise there is
already such a witness inside $W-x$. See [Two exits force four](TWO_NEUTRAL.md).
