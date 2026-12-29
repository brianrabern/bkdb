# Two exits force four

[Last departure](RIVAL_CUTS.md) · [Replay](ReplaySpare.lean) · [Lean theorem](TwoNeutral.lean)

Suppose the same two edges serve every replacement for $x$. Following
one replacement home tells us very little about what another one can
do. Instead, **change the replacement and make all the same moves up
to first contact**. The whole exterior of the first return is now
present on the second walk. We can count the cost of touching it.

## Statement

Work on one side $X$ of a sink of the selected shuffle in a minimum
counterexample. An **exit** of a witness on $W$ is an edge of $G$
from a release in $W$ to $X\setminus W$. Its source is low in the
witness and has no other exit, since the witness uses at least four
of its five side edges.

Take a [ready row](Qualification.lean) of $p\ge3$ releases with $p-1$
spares across. Suppose two members are high in a witness $J$ on $W$,
and one of them, $x$, is eligible to leave. These are the hypotheses
of an [offer](PrivateSides.lean).

**Theorem.** If $W$ has at most two exits, some witness in the same
sink has at least four exits. If $G[W-x]$ is 4-colourable, this holds
inside **every** first returning witness for **each** offered spare,
at the position of that return.

The two old exits may end at the same vertex or at releases. The
witness graphs need not be induced. See [Offer.four_exits and
Offer.four_at_contact](TwoNeutral.lean).

## Proof

We can set aside one case throughout. If a proper subset of a witness
support induces a graph that is not 4-colourable, take a critical
witness inside it. The larger witness has at least four edges across
the cut of the smaller one. All four are exits of the smaller witness,
since a [fixed vertex keeps](FixedTrace.lean) each witness neighbour
still present. Apply this first to $A=W-x$.

Choose a spare $w$ and exchange $x$ for $w$. Stop at the first witness
$F$ on $T$ meeting $A$. More precisely, all intervening moves must
use witnesses disjoint from $A$. We may prescribe any such prefix
and then walk home in the sink. The side neighbourhood of a stationary
row mate stays unchanged until contact, keeping $w$ here and $x$
across. Thus contact must occur.

Write
$$
S=A\cap T,\qquad B=T\setminus(A\cup\{w\}).
$$

**Both edges are used.** Every edge of $G$ between $S$ and $B$ was
an exit of $W$. To see this, [project](SinkProjection.lean) the
position back to the start. The projection fixes $A$ and sends $w$
to $x$. Indeed, the image of $w$ sees the stationary mate, so if
different from $x$ it would see $x$ by the clique property of
adjacent releases. Then it would lie in $A$, which is already fixed
pointwise. Hence the image of $B$ misses $W$. A fixed vertex in $S$
cannot see a fixed vertex in $B$ by retention of fixed neighbours,
or a release there by [closure under release neighbours](FixedFour.lean)
applied after projection. At a release in $S$ the side neighbourhood
has stayed unchanged since the swap, so the edge itself was present
at the start. Also, every neighbour of $w$ in $B$ is fixed, since
a release there would project to a neighbour of $x$ outside $W$.

If $w$ were absent, $F$ would have to leave the 4-colourable set
$A$ by at least four edges. Thus $w\in T$. Also $B$ is nonempty,
since $w$ needs four neighbours in $T$ and has at most three in $A$
by [the two outside contacts](PrivateSides.lean).
Count the cuts at $S$ and at $B$. Together they need eight edges,
of which $w$ supplies at most five. So $F$ uses both original exits.
See [FirstContact](FirstContact.lean) and [TightContact](TightContact.lean).

**Two exits go back.** The reverse trial would force $w$ to see
all five old neighbours of $x$ if $A\subseteq T$. Hence $A\setminus S$
is nonempty. Now count the two cuts in $J$ with $x$ on either side.
At least two edges go from $S$ to $A\setminus S$. These are exits of
$T$ since all of $A$ is still present and a fixed vertex cannot lose
a witness neighbour. This is [Departure.back_exits](TightContact.lean).

**Replay.** Pick a second spare $q$. Every intervening witness misses
$w$, since $w$ has two neighbours in $A$ and would need four more
in that witness. Also $q$ stays across by the unchanged neighbourhood
of the stationary mate. Start instead with $x\to q$. At each step the
same authorising witness is present and its proposed replacement is
still across. This suffices to copy the move. Its exchange domain
persists throughout the sink, and its release mate belongs to the
witness and remains a release. Induction gives the same final position
with $q$ in place of $w$. See [Departure.copy_move and Offer.replay](ReplaySpare.lean).

**Two more exits go out.** If $G[B]$ is not 4-colourable, use the
opening observation. Otherwise extend the replay to first contact
with $A$. This must use the same two edges, hence touch $B$. Stop
at the first witness $I$ on $Y$ touching $B$ after the replay, possibly
earlier than contact with $A$. All of $B$ is still here. No neighbour
of $w$ in $B$ occurs in $Y$, by [exclusion while a spare is across](RIVAL_CUTS.md).

Put $C=B\cap Y$. It is a nonempty proper subset of $Y$, since $B$
is 4-colourable. Let $e_B$ count exits of $T$ starting in $B$ at the
first position. Then
$$
4\le e_I(C,Y\setminus C)\le e_G(S,B)+e_B\le 2+e_B.
$$
For the middle inequality, count at each vertex of $C$. A fixed
vertex has four witness neighbours and keeps every one in $B$.
A release has five side neighbours at either position, and all its
neighbours in $B$ still take up places. Neither kind sees $w$.
Thus each fixed vertex can contribute at most its old contacts in
$S$, and a release at most those contacts plus its exits from $T$.
This is the [rival cut](RivalContact.lean).

So $B$ supplies at least two exits in addition to the two from $S$.
That proves the theorem.

## What remains

Two neutral exits can satisfy the numerical cut test at the starting
witness. Reusing them forces a larger supply elsewhere in the sink.
This rules out a uniform two-exit bound in a sink with an offer. It
does not exclude a return to a witness with four or more exits. With
additional exits a rival may bypass $B$ altogether. We also still
need an eligible departure. The book proof retains its use of density.
