# Replay in both directions

[The shuffle](SHUFFLE.md) · [The original replay](TWO_NEUTRAL.md) · [Main theorem](ReplaySquare.lean) · [All but one spare](ReturningSpares.lean)

Suppose we can replace $x$ by either $w$ or $q$. Could the two
returns just use different exits from the old witness? Instead of
counting all the exits, compare **how much of the old witness comes
back**.

Work on one side of a sink of the selected shuffle. Take a 5-critical
witness $J$ on $W$ and an [offer](PrivateSides.lean) at $x$. Thus a
ready row of at least three releases has two highs in $J$, one of
which is $x$, eligible to leave. Take distinct spares $w,q$ from its
pool. An exit of a witness is a side edge from a release in its
support to a vertex outside that support. Call a witness small here
if it has at most three exits. Its order is unrestricted.

Let $A=W-x$. After $x\to w$, allow any sequence of swaps authorised
by witnesses disjoint from $A$. A first return is a witness meeting
$A$ at the end of such a sequence. We can always get one by walking
home. The unchanged side neighbourhood of a stationary row mate keeps
$x$ across until contact. One can [replay](ReplaySpare.lean) the
entire sequence after $x\to q$.

**Theorem.** Take a first return with $w$. Replay with $q$ and
continue to a first return. At least one of these two returning
supports contains a witness with four or more exits at the position
of that return.

There is no bound on the exits of $W$ and no assumption that $G[A]$
is 4-colourable. In particular, [all but at most one spare](ReturningSpares.lean)
admit a first return containing such a witness. This is an existence
statement for each spare. The walks need not be the same.

## 1. Small returns are nested

For now the two walks can be completely independent. Write $T,Y$ for
the returning supports and put
$$
S=A\cap T,\qquad R=A\cap Y,\qquad
B=T\setminus(A\cup\{w\}).
$$
Let $M$ be the original row minus $x$, so $|M|\ge2$. Write
$d(S)=e_J(S,A\setminus S)$.

Suppose both returns are small. Then
$$
w\in T,\qquad d(S)+|M\setminus S|\le3.
$$
Indeed, all of $A$ is still here. Each of the $d(S)$ edges is an
exit of $T$, since a shared fixed vertex keeps all old neighbours
still present. The reverse trial forces each neighbour of $x$ in
$S$ to see $w$. If $w$ were missing from $T$, these edges to $w$
would also be exits, since a fixed witness vertex keeps every release
neighbour. That pays for the entire cut of $S$ in $J$, at least four
edges. So $w$ is present, and every missing row mate gives another
exit from $w$. This proves the inequality. The same holds for $R,q$.
See [RowCharge](RowCharge.lean).

At most three of the five neighbours of $x$ lie in $S\cup R$ or in
$M$. Indeed [qualification](Qualification.lean) gives two fixed
neighbours missed by both spares, hence absent from both returns by
the reverse trial. Thus
$$
|N_J(x)\cap(S\mathbin{\triangle} R)|
\le 3-|M\cap S\cap R|
\le 1+|M\setminus S|+|M\setminus R|.
$$
If neither shore contains the other, cut off $S\setminus R$ and
$R\setminus S$ in $J$. The edges in $A$ cost at most $d(S)+d(R)$
by uncrossing. Adding the edges to $x$ gives
$$
8\le d(S)+d(R)+1+|M\setminus S|+|M\setminus R|\le7.
$$
Hence **$S\subseteq R$ or $R\subseteq S$**.
See [NestedCuts](NestedCuts.lean) and [SpareNesting](SpareNesting.lean).

This alone prevents a bypass by two small returns. Say $R\subseteq S$.
The second return uses at least two old edges from $R$ to its
exterior by the two cuts at $q$. Every one missing from the first
return gives a further exit from $S$ in $T$. Its source is an old
release whose side neighbourhood stayed unchanged except for the
replacement of $x$. Meanwhile $d(S)\ge2$ by the two cuts in $J$ at
$x$, since $S$ misses an old neighbour of $x$. Thus at most one of
those edges can be missing. The returns share an actual side edge
into the exterior, even if a critical graph omits it.
See [Ready.common_exit](NoBypass.lean).

## 2. Replay forces strict growth

Suppose neither returning support contains a witness with four
exits. We now use the order of the walks. First $w$ returns on $T$,
then we replay with $q$ and continue to $Y$.

We may assume $G[B]$ is 4-colourable. Otherwise take a critical
witness inside $B$. Its cut in the first witness gives at least four
exits by fixed-neighbour retention. The same applies to the second
exterior. This is [inside_four](TightContact.lean).

**All of $B$ stays here during the continuation.** It is present
just after replay. Suppose an intervening swap is the first to move
a vertex of $B$. Its authorising witness misses $A$ and touches $B$.
It misses all neighbours of $w$ in $B$, since these are fixed and
[forbidden while $w$ is across](RIVAL_CUTS.md). Its part in $B$
needs four edges out, since $B$ is 4-colourable. Each costs an exit
from $B$ in $T$. Indeed, all of $T-w$ is still present. At a common
fixed vertex, the old four neighbours are compulsory. At a release,
all neighbours in $T$ still occupy places among its five. This is
impossible for a small return. See [FrontierCut](FrontierCut.lean)
and [ReplayFront](ReplayFront.lean).

Now suppose $R\subseteq S$. The rival $q$ has two fixed contacts
outside $W$ which cannot belong to $T$ while $q$ is across. Thus it
has at most three neighbours in $A\cup B$. The second witness must
extend beyond $A\cup B\cup\{q\}$. Cut it twice, with $q$ on either
side. At least two edges go from $Y\cap(A\cup B)$ to this new region.

* Those starting in $A$ start in $R\subseteq S$. They are old exits
  missing from the first return, so they cost exits of $T$ in addition
  to the two going back to $A\setminus S$.
* Those starting in $B$ cost exits of $T$ from $B$ by the same count
  that kept $B$ here.

This requires at least four exits of $T$. Therefore $R\not\subseteq S$,
and nesting gives **$S\subsetneq R$**. See [Offer.missed_plus](NoBypass.lean)
and [Offer.not_smaller](ReplayOrder.lean).

## 3. Put the first witness back

Replay the longer walk with $w$ in place of $q$. At its end the
first witness is present again. All of $A$ stayed here, all of $B$
stayed here, and we have restored $w$.

Now start with the second return and use the restored first witness
as its rival, with no further swaps. The very same count rules out
$S\subseteq R$. It only needs the second return to be small and the
restored witness to contain $w$. We need no estimate on the number
of exits after restoration. This proves the [theorem](ReplaySquare.lean).

## Two related counts

Write $n$ for the number of exits of $W$, $k=e_G(S,B)$ and $e$ for
the exits of $T$ starting in $B$. If $G[A]$ and $G[B]$ are
4-colourable and $n\le3$, both returns contain their replacements.
A bypass would need $k+2$ old exits, so the rival touches $B$.
The cut at that contact and the cut beyond $A\cup B$ give respectively
$$
4\le k+e,\qquad k+2\le n+e.
$$
Adding gives $6\le n+2e$, so $e\ge2$. With the two back exits,
**every** first return from such a start already has four exits.
[FourInSink](FourInSink.lean) handles uncolourable pieces by taking
a witness inside them. The [bypass inequality](Bypass.lean) itself
has no upper bound on $n$.

## Where this leaves density

[One witness for all the spares](COMMON_FIVE.md) extends the count to
non-nested returns. If all witnesses in the sink have at most four
exits, some witness has a four-edge cut with at least two vertices
on each side.

The four exits belong to an actual witness of the same sink. Four is
also the size of a permissible critical cut. Nothing above rules out
such a witness, or supplies the initial eligible row without a
structural hypothesis. The [complete proof](SHUFFLE.md#where-density-still-enters)
still uses critical density.
