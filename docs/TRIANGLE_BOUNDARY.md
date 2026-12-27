# How many turns must the stationary rows forbid?

Use the [triangle exchange problem](TRIANGLE_EXCHANGES.md). There is
one rainbow row $r$ and each port occurs at most twice, counting $r$.
Call the three triangles of $r$ terminals. Choose a set of selectors
disjoint from the terminals. Every other row either

* has a selector and two agreeing stationary entries, or
* has all three entries stationary.

Here *stationary* just means outside the chosen set of selectors.
In particular the choice of no selectors is allowed. As before, all
rows except $r$ must stay good throughout the exchanges.

Consider a stationary row with colors $c,c,b$ where $c\ne b$. At
each of the two agreeing triangles it forbids one turn, the swap
fixing $b$, if only that triangle moves. Record $b$ at each of these
two vertices. Record nothing at the singleton. Monochromatic rows
record nothing anywhere.

Write $B(v)$ for the set of colors recorded at $v$, $t$ for the number
of terminals with nonempty sets, and $k$ for the number of mixed
stationary rows. Put $m=3-t$.

**Theorem.** If the defect cannot be repaired, then

$$
2m < \sum_v \min\{2,|B(v)|\}.
$$

In particular $k+t\ge4$. Also $t\le k$ by the terminal
observation. Repeated bans of the same color at the same vertex count just once. The result holds at every finite
order, with arbitrarily many monochromatic stationary rows.

**Consequences.** Repair is possible in each of the following cases.

* At most one mixed stationary row, wherever it falls.
* Two mixed stationary rows with at most one terminal among their
  agreeing ends.
* Three mixed stationary rows with no terminal among their agreeing ends.

With just two mixed rows, a trap would therefore have exactly two
marked terminals. [Turning the agreeing ends together](TRIANGLE_TWO_ROWS.md)
excludes that remaining case. The theorem here extends [the independent selector argument](TRIANGLE_RETURN.md).
It leaves open both the general triangle problem and Conjecture 12.1.

## 1. Count internal edges, not all the owners

Assume there is no repair. Retain the selector rows as labeled edges
joining their agreeing ends. The edge color is their common color.
Start the [forest](TRIANGLE_RETURN.md#1-the-forest) at just the $m$
terminals with no recorded color. Each must be an owner by the same
singleton cut. Indeed a turn there alone preserves every stationary
row. The two cuts use up all five available incidences. In particular
these terminals meet no stationary row at all.

Recall the pattern. With incoming color 0 an owner has a guard
with one 0 edge on its single port and edges of colors 1 and 2 on
each other port. The possible sixth edge uses the single port.
The incoming occurrence is in $r$ at a root and on a doubled port
of the parent otherwise. Take a largest forest with distinct guards.
All its vertices are exhausted, so **only the outside vertex at the
end of a return can change a stationary row**. Its proposed turn
fixing $z$ is safe on these rows precisely when $z\notin B(v)$.

**Terminal observation.** Assign each marked terminal reading $x$ a
mixed stationary row marking it whose two colors both differ from $x$.
Such a row exists. Otherwise every ban that prevents a change of $x$
uses a pair reading $x$, so there is at most one such row. If none
exists both singleton tests still force five selector edges in addition
to the stationary occurrence. If there is one, the other turn is
unblocked by stationary rows and has room for only two active selector
edges, since the defect and that pair both use $x$. Both cases give
a repair. The assignment is injective because the omitted color
identifies the terminal. This proves $t\le k$.

More specifically, if the only ban at a terminal is
1, witnessed by a stationary row reading $0,0,1$ there at a 0, the
terminal reads 2 in $r$. Otherwise the turn fixing 2 changes its
defect entry and at most two active selector edges remain there.
Avoid their ports when putting 2 on the selectors. This repairs $r$.
The strict inequality is immediate when all three terminals are marked,
so in the forest count assume $m>0$.

For a vertex $D$ outside the forest let $d(D)$ count the edges to it
from doubled ports. For each **internal** forest edge charge one unit
to the outside end of its parent's original single edge. Write $p(D)$
for the number of these charges. The single edges go outside, since
the only foreign edge at a nonroot owner is its incoming doubled edge.
With $n$ owners,

$$
\sum d=4n-(n-m),\qquad \sum p=n-m,\qquad \sum(d-3p)=4m.
$$

We prove the local inequality

$$
d(D)\le 3p(D)+2\min\{2,|B(D)|\}. \tag{1}
$$

Two different bans already consume two of the six places, so $d\le4$.
For no bans use the [return proof](TRIANGLE_RETURN.md#2-returning-to-the-root).
If $d>3p$, take a minimum-depth doubled edge to $D$. Every earlier
owner whose original single edge reaches $D$ has a child and therefore
pays at least once. If an earlier single port meets $D$ twice, then
$d\ge4$. These four edges and the two contacts exhaust $D$, exactly
the [two-choice case](TRIANGLE_RETURN.md#3-when-an-ancestor-meets-the-end-twice).
Otherwise every turn lifts. As before, a failed repair gives a fresh
owner or a joint turn at a repeated guard. In particular an unmarked
outside vertex cannot receive a doubled edge directly from a root,
since that trial has no earlier owner.

## 2. Two tests with a prescribed fixed color

Suppose there is just one ban. We need only treat $d\ge3$ and $p=0$.
Indeed if $p>0$ a single edge and a stationary occurrence leave at
most four places. No strict ancestor on any branch can have its
original single edge at $D$ when $p=0$.

Prescribe a permissible fixed color $z$ at $D$. When $D$ is a
terminal, prescribe its defect color, so that the return changes
only the root entry of $r$. Call a selector edge active if its
color differs from $z$. We use two sufficient tests.

**Clear ports.** Some active doubled edge reaches $D$, no label
meets $D$ on all three ports actively, and each label has at most
three active incidences there. Choose a parent $T$ of minimum depth
among the active doubled edges. Give every other selector $z$ on
a port free of active contacts at $D$, subject to the earlier guards
on the return. Their doubled contacts with $D$ are inactive, so
the ordinary [return choices](TRIANGLE_RETURN.md#2-returning-to-the-root)
work. In particular a possible sixth edge by itself costs nothing.

If the incoming color at $T$ differs from $z$, turn $T,D$ together
fixing $z$. Put $z$ on the chosen doubled port. Its active edge is
internal and its mate is inactive.

Otherwise call the incoming color 0. First turn $D$ fixing 0 and
then turn $T$ from 0 to 1. Relabel the other colors and doubled
ports so a 1 edge on the first doubled port goes to $D$. Choose a
color occurring on only one doubled port at $D$ if possible. In the
table the three digits give the guard colors on the single, first
doubled and second doubled port, respectively.

| Active contacts at $D$ | Before | After |
| --- | --- | --- |
| Second doubled port misses $D$ | 120 | 120 |
| It sends a 2 but no 1 | 021 | 021 |
| Both doubled ports send a 1, neither sends a 2 | 021 | 120 |

These cases exhaust the possibilities since at most three active
contacts occur and at least one port is clear. In the last two cases
the single port has no active contact. After the first turn every
changed pair sees 1 or 2 on its port. After the second turn the
chosen 1 edge reads $0,2,2$. On the second doubled port a changed
2 edge sees 1 in the second case and a changed 1 edge sees 0 in
the last case. The single edge sees 0 or 1. In the last case turn
the guard with $T$.

**Direct turn.** An active doubled edge comes from an owner $T$
whose incoming color differs from $z$, and there is at most one
active incidence at $D$ outside its guard. Turn $T,D$ together as
above. We need not take the nearest parent. A single earlier active
contact on a doubled port is harmless. In the earlier owner's local
coordinates it turns 0 to 1 fixing 2. On its chosen branch port a
further contact must be the paired 2 edge, already safe. On the
other doubled port, if the contact reads 1, put 1 there before and
0 after, following the owner. If it reads 2, put the new color of
that entry at $D$ there throughout. The single port can take the
remaining color. A lone active sixth edge is handled as usual.

As in the return proof, combine consecutive turns fixing the same
color. Whenever a selector changes with its owner it fixes that same
color. These row checks therefore give legal component exchanges.

## 3. One ban costs at most two

Use a witness $0,0,1$ to the ban 1 at $D$, with $D$ reading 0.
At most one selector incidence reads 0, at most two read 1 and at
most two read 2. First fix 2. At least one doubled edge is active
since $d\ge3$. There are at most three active edges. Failure of
the clear-ports test puts all three on distinct ports of one label
$H$. It belongs to a forest owner, since one edge is doubled.
Failure of the direct test forces that owner's incoming color to be 2.
At least one doubled edge of $H$ reads 1.

If $D$ is not a terminal, now fix 0. All active incidences outside
$H$ read 2. If there is at most one, use the direct turn at $H$ on
the 1 edge. Otherwise both 2s are outside $H$, so $H$ has at most
two active edges and all other labels together have at most two.
The clear-ports test works.

If $D$ is a terminal it reads 2 in $r$. Trying the singleton turn
fixing 0 at $D$ forces three selector edges on all ports of one
label, of colors $1,1,2$. This must be $H$ by the 1 edges. Thus
the one available 2 is on $H$, necessarily on its single port.
The first three active edges already used one single port. There
are at most two doubled edges, a contradiction. This proves (1).

## 4. Why equality fails

Summing (1) gives the weak inequality. Suppose equality holds.
Every outside vertex attains (1). Since a charge needs a single
edge, the six places at $D$ give

$$d(D)+|B(D)|+\mathbf 1_{p(D)>0}\le6.$$

Thus $p\le1$ everywhere and $p=0$ at a marked vertex. Each parent
has at most one child. A marked vertex receives exactly two doubled
edges if it has one ban, four if it has two. Three bans are impossible.

**All the doubled edges at a marked vertex come from one parent.**
For two bans the four edges use all remaining places. The vertex
is not a terminal. With the remaining fixed color, at least two
edges are active and every single port is clear. Failure of the
clear-ports test requires all four active edges on one guard.

For one ban use $0,0,1$ again. If either doubled edge is active
with 2 fixed, the three-edge argument in §3 still applies. At a
nonterminal it gives a repair. At a terminal both doubled ports of
$H$ are present and its owner has incoming color 2. If neither
edge is active, $D$ cannot be a terminal since both 2s are needed.
At this nonterminal both doubled edges read 2. If their labels
differ, fix 0. Each owner label can use just one doubled port and
its single port at $D$. Unused labels have at most the two 1s.
Every label therefore has a clear port and at most three active
edges. This proves the assertion.

A root sends no doubled edge to an unmarked outside vertex by §1.
Its outside edges therefore come in even numbers. Since it has
at most one child and four doubled edges, it has no child. All
owners are now roots. No marked terminal can exist. Indeed the
one-ban terminal above needs a root with its own defect color,
which belongs to that terminal alone. A two-ban terminal has
insufficient room for four doubled edges.

**Each root must send all four edges to the same vertex.**
Otherwise it sends two pairs to one-ban vertices. At such a vertex
both doubled edges read 2 in the local coordinates. If the root
reads 1, turn the root and this vertex together fixing 0. Other
labels have at most the two 1s and cannot interfere. Thus the
root reads 0. Its guard must have a 1 on the single port at this
vertex, or the clear-ports test fixing 0 works. This 1 must be on
the sixth edge, since the original single edge reads 0.

In the original color names, for a root reading $a$ with doubled
colors $b,c$, the vertex receiving the two $b$ edges therefore
needs the sixth edge to read $c$, and the vertex receiving the
two $c$ edges needs it to read $b$. Impossible.

Finally every marked vertex receives all four edges from its own
root. The two remaining places must both read that root's incoming
color. But any stationary row marking the vertex has another agreeing
end. This would require two different roots with the same incoming
color. This proves strictness. Each mixed stationary row contributes
at most two to the sum, giving $k+t\ge4$.

## 5. Verification boundary

[TripleBoundary.lean](../proofs/bk9-core/TripleBoundary.lean) imports
[TripleReturn](../proofs/bk9-core/TripleReturn.lean). It checks the
color tests, the local one-ban count on normalized incidences, the
revised forest balance and the local equality arguments. In particular

* `zero_case` adapts the previous return certificate to charges from
  internal edges. `one_case` uses failure of the two tests at the
  appropriate fixed colors.
* `Marks.inject` checks the terminal assignment count.
* `Ledger.one_row` and `Ledger.two_rows` check the weak-bound
  consequences given the local ledger and terminal inputs.
* `strict_or_exact` gives the strict bound or equality everywhere.
  `Point.tight_terminal`, `Point.tight_other`, `Point.tight_four` and
  `Point.sixth` check the local equality restrictions.
  `Geometry.impossible` excludes the resulting root data.

The translation of actual rows and exchange paths to these tests,
the assembly of the ledger, and the extraction of the equality
geometry are paper arguments. This is not an end-to-end Lean proof
of the triangle theorem.

    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleCascade TripleReturn TripleBoundary; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
