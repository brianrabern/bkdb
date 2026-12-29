# What can the shuffle change?

[Blank separation](BlankPacking.lean) · [Hall's theorem on a row](RowClosure.lean) · [The invariant](SinkPalette.lean) · [Dependency audit](CompareAudit.lean)

Fix the colours of the vertices that stay put. Could we finish
colouring a row by changing two of its members, even though every
single replacement fails?

**At a blank with an offer, the same shortage of colours persists
throughout the sink.** There is a set $H$ of colours such that at
every reachable position some clique of more than $|H|$ releases
can use only colours in $H$. We choose $H$ *before* we choose the
position. The clique can change.

For example, if the original row has three members, either three
vertices are confined to two colours, or two are confined to one.
In the latter case even the name of that one colour can be kept
the same throughout the shuffle.

The condition on the fixed colours matters. This gives a reason
to study how to recolour the fixed vertices. Counting more edges
out of the old witness cannot by itself change these lists.

[Recolouring the fixed components](FIXED_REPAIR.md) gives a common
graph we can recolour arbitrarily before choosing an occupant. With
the seat empty every such colouring extends over the private parts
of all the chosen witnesses at once.

## Put the blanks apart

Work in a sink of the selected one-side shuffle under the minimum
counterexample hypothesis. Write $X$ for our side and $F$ for its
fixed vertices. These are the vertices that do not release.
The set $F$ stays the same throughout the sink. A *hole* is a
fixed vertex short of its maximum side degree over the sink.

Choose a [largest four-colourable set](BLANK_PALETTE.md) $Y$ over
the sink, breaking ties at that position by including as many fixed
vertices as possible. All blanks $X\setminus Y$ release. We can
choose the blanks to satisfy the following stronger conclusions.

* Any two blanks have distance at least three **in the whole graph**.
* A component of $G[F]$ touched by a blank is free of holes and
  touches no other blank.

Here is the trick. Pick a blank $x$. The set $U=Y+x$ needs five
colours. Replace $U$ by the **union of the supports of the critical
witnesses in it**. This changes none of the possible locations for
the blank. Deleting a vertex works exactly when it hits every witness.

Apply the [high or low four lemma](BlankCore.lean) to that union.
It has a place for the blank at a release $v$ with five neighbours
in the union. A high works, and in the other case any of three
members of the low four works. Five is the entire side degree of
$v$. Thus **every side neighbour of $v$ lies in a witness avoiding
all the other blanks**. The witnesses may be different. Moving the
blank to $v$ preserves both optima. See [BestPaint.cover](BlankSupport.lean).

Settle this blank and repeat, leaving settled blanks in place. In
any nonempty subset of the final blanks, take the last one settled.
Every one of its side neighbours occurs in a witness avoiding the
other members of the subset. This is the [packing property](BlankPacking.lean).

Apply it to a pair. The two blanks cannot be adjacent. If they
touch the same fixed component, take a witness containing the fixed
neighbour of the later blank and avoiding the earlier blank. But
[a witness meeting a fixed component](SpareBarrier.lean) contains
every release touching it. Indeed, a fixed path leaving the witness
can only enter a pendant tree of fixed vertices attached by one
edge. No release can be reached there. This gives a contradiction.
Applying the property to a singleton and using
[component clearance](HoleReset.lean) rules out holes.

A common release neighbour would put both blanks in the same
release clique. A common opposite neighbour would give them the
same opposite four, again making them adjacent. This proves the
[distance assertion](BlankDistance.lean).

## Erase a clique

The following observation uses only Hall's theorem. Colour $R\cup Z$,
where $R$ is a clique disjoint from $Z$. Suppose no member of a set
$I$ of additional vertices can be added, even if we recolour $R$.
Write $L(v)$ for the colours missed by the neighbours of $v$ in $Z$.

**One tight set accounts for every rejection.** Some $T\subseteq R$
satisfies
$$
L(v)\subseteq c(T)\qquad(v\in T\cup I).
$$

Indeed, for $i\in I$ take a deficient set of lists in $R+i$. It
contains $i$, since $R$ is coloured. On deleting $i$ we have a
set $T_i$ already using $|T_i|$ different colours. Hence the union
of the original deficient lists is exactly $c(T_i)$. Take
$T=\bigcup_i T_i$. [common_tight](RowClosure.lean)

Now suppose $R\cup I$ is a clique. Any selection of more than
$|R|$ of its members includes more than $|T|$ from $T\cup I$.
None of these selections can be coloured against the same exterior.
This is the elementary exchange property of a transversal matroid.

## Apply it at a blank

Let $D$ be the release group of a blank $x$, consisting of $x$ and
all its release neighbours. Put $R=D-x$ and $Z=Y\setminus R$.
Separation gives $R\subseteq Y$. Let $Q$ be the opposite four of
$x$. Take $I$ to consist of $x$ and **all** $w\in Q$ for which
$x\to w$ is a permitted move. Each $Y+w$ is uncolourable by
maximality in the sink.

The clique $D\cup Q$ has $|R|+5$ vertices. Each has at most
$5-|R|$ neighbours outside it. And for every vertex of $R\cup I$,
**its neighbours in $Z$ are exactly its neighbours in $F$**.
Indeed a release adjacent to a member of $D$ belongs to $D$.
A release seeing a member of $Q$ has the same opposite four as
$x$ and also belongs to $D$. See [Packed.row](BlankRow.lean).

Consequently the lists in the Hall argument depend only on the
fixed colouring. Each has size at least $|R|-1$, so $T$ omits at
most one member of $R$. If it omits one, every list on $T\cup I$
is exactly $H=c(T)$.

## Why the same shortage survives every walk

Suppose $x$ has an [offer](PrivateSides.lean). A ready row of at
least three releases contains $x$ and another high of its witness,
and $x$ is eligible to leave. We can use the entire group $D$.
The [row classification](SinkRows.lean) applies to those same two
highs, and a reserved pair is too small.

[Follow the domain](FollowRow.lean) along an arbitrary walk to $t$,
adding new members as necessary. At least $|D|$ members of the
enlarged domain are here at $t$. Since we are in a sink, carry
that domain back to the start. Each member originally here is in
$D$. Each member originally across could have replaced $x$ directly
at the start, using its original witness and mate. Thus every one
of the members here at $t$ belongs to $R\cup I$.

Apply the preceding Hall observation to these $|D|$ or more members.
More than $|H|$ of them are confined to $H$ against the original
fixed colouring. They are still releases. This proves
[Offer.throughout](SinkPalette.lean), with
$$
|D|-2\le |H|\le |D|-1.
$$

For different blanks these certificates use disjoint vertices,
since each stays inside its original blank's closed neighbourhood.
Any partial colouring keeping the fixed colours must therefore
leave at least one blank per original blank with an offer.

## Where a gain must come from

To colour a deficient clique one must give some member a colour
outside $H$. A fixed neighbour previously bearing that colour must
change. This is [ShortClique.change](SinkPalette.lean).

There is a sharper statement when only one row is replaced but
the exterior may be recoloured arbitrarily. If a larger selection
from $R\cup I$ can be coloured with all of $Z$, the new lists of
**every** member of $R$ are identical and have size $|R|-1$.
Otherwise the new exterior colouring extends over $R$ by Hall,
and the same argument blocks the gain. Indeed a deficient subset
of $R$ has to be all of $R$ since every list has size at least
$|R|-1$. See [Alternatives.gain](RowAlternatives.lean).

The proof still needs density. We have neither shown that a
separated optimum has a blank with an offer nor found a way to
change the fixed colours that resolves a shortage without creating
another one. The last list assertion concerns a gain with $Z$
retained. A walk changing other rows may change $Z$ as well.
