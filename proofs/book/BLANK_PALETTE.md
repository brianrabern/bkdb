# Which exits can a replacement use?

[The shuffle](SHUFFLE.md) · [The colouring lemma](PALETTE_CUT.md) · [Lean](UsableExits.lean) · [Dependency audit](CompareAudit.lean)

Suppose a high leaves a critical graph. The returning graph needs
two exits. Could we have a hundred exits and still have too few?

Imagine that along each exit the
colour changes from red to green or from blue to yellow. Rename
the colours outside. However many edges there are, we have only two
restrictions on the permutation, and neither colour on either side
has two different partners. We can do better than count edges.

**The test.** In the position described below, every spare needs two
exits whose colours agree at one end and differ at the other. The
outside ends must lie in one connected piece touching the spare,
even after we delete all the fixed components private to its rivals.
The same colouring works for testing every spare.

[The whole sink](SINK_PALETTE.md) admits a stronger simultaneous
description. We can separate every pair of blanks and track one
deficient set of colours across all reachable positions.

## Leave a blank

Work in a sink of the selected shuffle on one side $X$ of a minimum
counterexample. Among all positions in the sink, colour as many
vertices of this side as possible with four colours. At the chosen
position break ties by colouring as many fixed vertices as possible.
A vertex releases if deleting it from the side saves exactly five
in the partition cost. Call the other vertices fixed.

Let $Y$ be the coloured set and let $x$ be **any** blank. Then
$Y+x$ cannot be four-coloured. For every permitted move replacing
$x$ by $w$, neither can $Y+w$. Otherwise we would colour one more
vertex in a reachable position. This is why we can compare all
replacements before making any move. There may be other blanks.
[BestPaint.swap](BlankTrial.lean)

Where can we leave this blank? Put $U=Y+x$ and
$$
D=\{v\in U:G[U-v]\text{ is four-colourable}\}.
$$
Take any 5-critical witness $J$ on $W\subseteq U$. Every such witness
contains $D$, since omitting a member would give it a four-colouring.

**Either the blank can be put at a high of $J$, or it can be put
at any of three releasing vertices of one low four-clique of $J$.**
These choices retain both optima. In particular all blanks release.

To see this, suppose every vertex in $D$ is low in $J$. A fixed
vertex $v\in D$ keeps all four witness neighbours in $D$. Indeed,
if $z$ were an exception, there would be a witness inside $U-z$.
It would contain $v$, contradicting [retention](FixedTrace.lean)
at $v$. For a release $v\in D$, colour $U-v$. The four neighbours
of $v$ in $J$ have four different colours, since otherwise $J$
could be coloured. There is at most one more neighbour in $U$.
At least three colours occur just once, so we can move the blank
to any of those three neighbours.

Thus $J[D]$ has minimum degree at least three. By Gallai's theorem
on lows, an end block is a clique or an odd cycle. Its non-cut
vertices have degree at least three there and the side has no
five-clique. Hence it is a four-clique. At least three vertices
have just three neighbours in $D$. They release and each has a
fifth neighbour in $U$, since otherwise the blank could move to
all four witness neighbours. This proves the alternative.
[high_or_four](BlankCore.lean)

A high also releases. Moving the blank to a release would improve
the tie if $x$ were fixed. Thus $x$ releases too and the indicated
choices preserve the tie. [BestPaint.locate](BlankTrial.lean)

## Test a departure

Suppose the blank is now a high $x$ with an [offer](PrivateSides.lean)
on $W$. This means a ready row of at least three releases with two
highs in $J$, one of them $x$ eligible to leave. Put
$$
A=W-x,\qquad B=Y\setminus A.
$$
Fix a proper four-colouring of $Y$. Keep its colours $c$ on $A$.
On $B$ we may even use an arbitrary new proper four-colouring $d$.

For a spare $w$, delete from $B$ every fixed component private to
another spare $q$ of this row. These are the components in the graph
on all fixed vertices containing a neighbour of $q$ outside $W$.
Keep only the remaining components touched by $w$. In each such
component $C$ record the pairs
$$
E_C=\{(d(v),c(u)):v\in C,\ u\in A\text{ releases},\ uv\in E(G)\}.
$$

**Some $E_C$ has two distinct pairs with a coordinate in common.**
This is [Offer.usable](UsableExits.lean). In particular, if the
pairs in each component are a partial matching of the two palettes,
the proposed configuration is impossible.

**Proof.** Take a 5-critical witness $F$ in $Y+w$. It avoids all
the deleted vertices by [separation of spares](RIVAL_CUTS.md).
Every crossing of $F$ between $A$ and $B$ starts at an old release
by the [immediate case of the return lemma](FirstContact.lean).
We can therefore work just with the components and edges of $F$,
ignoring unused vertices. The spare has at most three neighbours
on either shore and at most five altogether. Indeed it sees at least
two row mates in $A$ and has at least two fixed contacts outside
$W$ on the new side.

Suppose the pairs in every touched component form a partial matching.
Give $w$ a colour $a$ missing on its neighbours in $A$. Some component
must prevent extension, since the components can be coloured
independently. This component touches $w$, since the original
colouring of $Y$ already extends $c$.

If $b$ is missing at $w$ in this component, the pair $(b,a)$ must
occur. Otherwise send $b$ to $a$ and match the three remaining
colours avoiding all recorded pairs. This is possible since at
most one entry in each row and column is forbidden. We could then
extend over the component.

Only one $b$ can be paired with $a$. So the component needs three
neighbours of $w$. That leaves at most two neighbours in $A$,
hence a second choice of $a$. The same component must prevent this
choice too, pairing the same $b$ with two different colours.
$\square$

## When the cut determines a list

The matching argument works more generally. Suppose no $E_C$
contains a complete $1\times3$, $2\times2$ or $3\times1$ rectangle.
Any missing pair can still be prescribed. A Hall shortage after
deleting its row and column would give an all-forbidden rectangle
whose dimensions sum to at least four. [Room.matching](PaletteMatch.lean)

Here take the components of **all** of $G[B]$, before the deletions.
The two shore colourings may now be chosen independently. For each
spare $w$ let $P$ and $Q$ be the colours missing on its neighbours
in $A$ and $B$ respectively. Then all exterior neighbours of $w$
are in one component $C$, and
$$
|P|+|Q|=3,\qquad
Q=\{b:\text{ for every }a\in P,\ (b,a)\in E_C\}.
$$
Thus two spares meeting the same component with the same inside
list have exactly the same outside list. [Offer.same_list](BlankExits.lean)

Indeed, a component vetoing $a\in P$ now needs at least two
neighbours of $w$, since three missing colours would give a forbidden
column. It must be the same component for every $a$. Writing $Q_C$
for its missing colours gives $Q_C\times P\subseteq E_C$, whence
$$
3\ge |P|+|Q_C|\ge 8-d_A(w)-d_C(w)\ge3.
$$
Equality uses all five contacts. One extra complete row would give
a forbidden rectangle. See [concentrate](PalettePieces.lean) and
[the passage to the host graph](PaletteExits.lean).

## What remains

The existing proof still uses density. We need to get from a
blank to a legal departure for which some spare fails the
test. The low four-clique alternative need not supply a high by
this argument, and a high alone need not supply an offer. Even
given an offer, private fixed components are separated, but other
releases can join them in $G[B]$. The missing step is to control
the colour pairs along those connections.
