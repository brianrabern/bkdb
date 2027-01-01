# What survives a change of position?

[The shuffle](SHUFFLE_TALK.md) · [One position](WITNESS_UNION.md) · [The holes](SINK_INVARIANT.md) · [Lean audit](CompareAudit.lean)

Two witnesses in different positions may never occur together. Can we
still count the eight exits we save by taking their union?

**Carry both to any one position. Each hole adds one exit and can
hide at most one edge of a cut.** These are the only corrections we
need. The length of the walk never enters. A second argument shows
why we sometimes have to leave two exits over after taking the union.

## The invariant

Work on one side $X_s$ in a sink of the selected shuffle under the
minimum counterexample hypothesis. Its fixed set $F$ is constant.
The other vertices, the releases, have side degree five. A hole is
a fixed vertex one neighbour short of its maximum side degree in
the sink. Write $H_s$ for the holes and $h_s(D)=|D\cap H_s|$.
An exit of $W\subseteq X_s$ goes from a release in $W$ to $X_s-W$.
Write $e_s(W)$ for their number.

Let $W$ be the support of a 5-critical witness at $s$, or any union
of such supports. Put $D=W\cap F$. Choose any position $t$ and
[match](FIXED_SUPPORT.md) $X_t$ back to $X_s$. Take the inverse
image $A$ of $W$ under the matching. We call $A$ a shadow. It can
be 4-colourable. Still,

$$
                 8-e_t(A)+h_t(D)=8-e_s(W).
$$

**Proof.** Start five directed edges at each release in $W$. Each
is either internal or an exit. The matching preserves the releases
and all edges between them, so only internal edges ending at fixed
vertices matter. A fixed vertex in $D$ keeps all its release
neighbours inside the set, both in $W$ and in $A$, by closure in
the original witness and projection back to it. At $s$ it has
maximum side degree, and its fixed neighbours never change. Thus we
lose exactly one internal edge for each hole of $D$ at $t$. Each
lost edge adds one exit. $\square$

If two individual witnesses have the same fixed part $D$, matching
them identifies their supports. Indeed, every release in either
witness has a fixed neighbour in it. The matching identifies all
release neighbours of each vertex in $D$, since both positions have
maximum degree there. Hence the two exit counts agree. Denote this
intrinsic number by $n(D)$.

See [the matching](TransportMap.lean), [the exact count](TransportMass.lean)
and [fixed_exit_count](TransportCore.lean).

## Cutting a shadow

From now on take one reference position and suppress its subscript.
Call a set a **guard** if each fixed vertex in it keeps all its
present release neighbours and every fixed neighbour that occurs
with it in some witness anywhere in the sink. Shadows are guards by
projection and fixed-neighbour retention. Unions of guards are guards.

If a guard $U$ meets a shadow $A$ of one witness but misses part
of it, at least $4-h(D)$ exits of $U$ end in $A$. Pull the split
back to the original witness. Criticality gives four edges.
At most $h(D)$ of them are missing, by the proof above. Every
surviving edge starts on the $U$ side at a release, by the guard
property. This proves the claim.

Thus for intersecting incomparable shadows $A,B$ of witnesses with
fixed parts $D,E$,

$$
       e(A\cup B)+8\le e(A)+e(B)+h(D)+h(E)=c(D)+c(E),
       \qquad c(D)=n(D)+2h(D).
$$

The first hole charge pays for the extra exit. The second allows
a cut edge to be missing. There is no assertion that the union
of two arbitrary shadows itself comes from a single position.

If a further guard splits the union, it splits at least one member
because the members meet. So the error in this next cut is at most
$\max(h(D),h(E))$. And if a third shadow with fixed part $C$ meets
the union and $c(D)+c(E)+h(C)\le11$, it lies entirely inside.
Otherwise the union needs at least $4-h(C)$ exits and has at most
$3-h(C)$.

See [Projection.pays](TransportCut.lean), [Cohesive.union and
Cohesive.merge](TransportUnion.lean) and [Recorded.closure](TransportFamily.lean).

## Two exits or a different hole for every spare

Here is a way of testing the union against the actual moves. Work at
a local minimum of the number of minimal uncolourable supports.
Let $U$ be any guard. Collect distinct spares offered on minimal
supports inside $U$. They can come from different rows and departures.
An [offer](PrivateSides.lean) uses a ready row of size at least three
with two highs and a permitted departure.

**If $e(U)\le1$, each such spare $i$ has its own hole in $U$.
Whenever a witness uses that fixed vertex, $i$ must be present on the
side.**

Indeed the [immediate return](ImmediateReturn.lean) supplies a new
witness $T$ through $i$, meeting the old support. Delete $i$.
Every nontrivial cut of $T-i$ has at least two edges by counting
the cut in $T$ with $i$ on either side. If $T-i$ left $U$, those
edges would be exits of $U$, by the guard property. Hence
$T-i\subseteq U$.

The spare has at least two fixed neighbours outside the old support
and uses at least four of its five side neighbours in $T$. Thus
$T-i$ contains one of these fixed neighbours $z$. It gained the
neighbour $i$ in this swap, so was a hole. The [barrier](SpareBarrier.lean)
excludes $z$ from every witness while $i$ is absent. In particular,
the immediate return for another spare cannot use $z$. This gives
the required distinct holes. See [Offer.confined and
Guard.holes_or_exits](TransportTrap.lean).

**Example.** Let $W$ be an offered minimal support with fixed part
$D$. Take a witness with fixed part $E$ at any position where one
offered spare is absent from the side. If $D,E$ intersect and are
incomparable, then

$$
                       n(D)+n(E)+2h(E)\ge10.
$$

Otherwise the union of $W$ and the shadow has at most one exit.
The hole for the absent spare cannot be in $W$, so it is in $E$,
a contradiction. In particular two such supports live together
only if they have at least ten exits between them.

More generally attach $q$ fixed parts $E_j$ to $D$. Each meets $D$,
misses some vertex of $D$ and contributes a private vertex outside
$D$ and all the other $E_j$. When adding a shadow, count its cut
against the union so far and the cut of the original $W$ against
this shadow. The latter still costs four every time. Hence

$$
            e(U)+8q\le n(D)+\sum_j c(E_j).
$$

We may replace $e(U)$ on the left by two unless the attached fixed
parts contain a distinct forcing hole for each spare offered on $W$.
See [reserve and Offer.ten](TransportReserve.lean).

## A colouring criterion at one reference position

Take the [catalogue](SinkCores.lean) of minimal fixed sets which,
together with the releases, need five colours somewhere in the sink.
Such a core is live precisely when it has no hole.

Suppose $c(D)\le5$ for every core, tested at **one** position $s$.
Suppose also that at every reachable uncolourable position with
no new live cores relative to $s$, at least one live core has an
offer on a witness with that fixed part. Then some reachable
position has a 4-colourable side.

**Proof.** Keep every core blocked at $s$ blocked and maximize the
number blocked. If the side is still uncolourable, take an offer
on a live core $D$. Each choice of spare blocks $D$. By maximality
each must revive some other core. Two choices give a
[private triple](HOLE_GEOMETRY.md) with centre $D$ and rivals $A,B$.
Both rivals meet $D$, and each of the three has a private vertex.
Now return to the original reference $s$. The centre was live
there. Attaching the two rivals there gives

$$
                     16\le n(D)+c(A)+c(B)\le15.
$$

This contradiction proves the criterion. No acyclicity assumption
is needed. See [Recorded.triple](TransportTriple.lean) and
[colour_by_five](TransportFive.lean).

[Exact return of a row](ROW_CYCLE.md) improves this criterion. It suffices to bound the intrinsic exits of the initially blocked cores by three, with no bound on the live cores or the number of holes.

## What is missing

The exit count transports exactly. The eight-exit saving still has
a cut error. The proof does not show that a reference with the
bound of five exists, or supply the required offer on a remaining
core. In particular, a core with six intrinsic exits already fails
the uniform test at every position. The more flexible
[colour_by_transport](TransportTriple.lean) allows different
references for different triples. The [full proof](SHUFFLE.md#where-density-still-enters)
still uses critical density.
