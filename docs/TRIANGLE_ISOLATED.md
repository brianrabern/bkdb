# A selector visible on one board

**Theorem.** Consider the [three simultaneous boards](TRIANGLE_SLACK.md#1-the-boards)
with at least four ordinary guards per target. Allow three full
monochromatic extras, one of each color, and a fourth extra $Z$
with one edge on each port. If $Z$ uses two colors, some choice
disconnects the demands on some board. The argument works at every finite order.

This rules out the [57-triangle case](TRIANGLE_STARS.md#5-the-new-boundary).
The argument uses the earlier local projection tests. The new
bound on a full label in §3 is structural.

Number the colors so $Z$ uses 1 and 2. On boards 1 and 2 it loses
an entire port, so we can ignore it there. On board 0 we must
still account for its three edges. The proof will give the
following impossible count for $N\ge12$ ordinary guards.

| Source of charges | Upper bound |
| --- | ---: |
| Full extras on boards 1 and 2 | $4\cdot3=12$ |
| Full extras on board 0 | $2\cdot4=8$ |
| $Z$, including the extra receipts it permits | $3$ |
| **Total needed** | **$2N\ge24$** |

## 1. Paths and tips

Suppose all three boards are trapped. As in the simultaneous model, count
all active occurrences at a demand, even when a different label
has an empty port. For now assume $Z$ has no
star, meaning no vertex touches all three of its edges. Section 5
handles a star. All background labels then have degree at most
two at each vertex on their board. Indeed an ordinary guard on
another board projects to one color. The
[split count](TRIANGLE_GROWTH.md#3-disjoint-edges) makes every
guard port a path $dmt$ from its demand through a middle to a tip.

Put $d,m,t$ inside, choosing that port. Some other label blocks,
with a crossing edge on each port. It is unique since at most
five incidences remain at $m,t$. It is a background label by the
[five-contact argument](TRIANGLE_REPLAY.md#why-five-suffice),
which also works for disjoint edges. Call the path a *client*
of its blocker. The blocker meets both vertices. A monochromatic
blocker has the color opposite to the last edge, since that last
edge takes two of the four slots of its own color at $m,t$.
A path whose two colors differ therefore needs both blocker
contacts at the tip if the blocker is monochromatic.

Middles are distinct, and at most two paths can end at a tip.
Two middles at one vertex would leave no blocking contact there.
Three paths of one guard with a common tip violate
[overlap](TRIANGLE_GROWTH.md#the-overlap) on that singleton.
For three tips in general, the only remaining incidence would
have to belong to each path's blocker. On a monochromatic board
the three last edges would then all have the same color. On
board 0, if the blocker is $Z$, each middle needs the two ports
missing the tip. Those two singleton edges would have to meet
three distinct middles, which is impossible.

A middle cannot be a tip either. Here is the
[earlier argument](TRIANGLE_FOUR.md#a-middle-cannot-be-another-paths-tip)
without the color assumption. Suppose a path through $q$ ends
at the middle $m$ of a path ending at $t$. The one remaining
incidence at $m$ forces the same blocker for both paths, with
two contacts at $q$ and two at $t$. Its port at $m$ misses both
$q,t$. Take the first path and follow this port from $m$ to
$w$. Only the guard of the second path can block, using its port
at $m$ and two more ports at $w$. A single vertex cannot supply
three ports. Add that demand and $t$. There is at most one spare
incidence at each of $t,w$, giving a clear cut.

## 2. Where a second receipt goes

Count how many paths each ordinary guard blocks on the two other
boards. We use the following [projection tests](TRIANGLE_MIXED.md#3-what-a-second-client-costs-on-board-0).

* On boards 1 and 2 each ordinary projection receives at most one
  client. The version allowing arbitrary path colors is needed
  when projecting from board 0.
* On board 0 it receives at most two. A second receipt requires
  three reserved ends of $Z$. Write $E$ for the number of such
  second receipts and $f_Z$ for the direct clients of $Z$. Then
  $2f_Z+3E\le6$.

Here are details of the second application. In the pair test a
shortage of both colors forces $Z$. For a tight overlap, if
neither test uses $Z$, the two common contacts force the same
monochromatic blocker. For a disjoint port use the
[two separate enlargements](TRIANGLE_MONO.md#3-testing-an-ordinary-guard).
A new vertex cannot block alone, including by $Z$, and the old
background slots are exhausted. This is the only change needed
for the full monochromatic extras. The triple tests have fewer
than three free slots altogether. The reservations are disjoint
by the [pair accounting](TRIANGLE_MIXED.md#3-what-a-second-client-costs-on-board-0).
For a direct client charge its middle twice if it has two contacts
of $Z$. Otherwise charge its middle and tip once each. In the
latter case the tip has two contacts of $Z$, enough even for two
tips. The only partially occupied reservation site has one
contact of $Z$ and at most one spare incidence. It cannot be a
direct middle or a tip charged one. This proves the bound. In
particular $f_Z+E\le3$.

A guard that receives on **both** other boards earns one further
charge, called a bonus. Every one of its ports must use both
colors. If the first colors are $x,x,y$, project to color $y$.
The three edges are the two last edges of the first two paths
and the first edge of the third. All meet a client's two vertices.
The third edge misses the first two by §1. Hence the first two
paths have a common tip. They have colors $x,y$ in that order.

These two paths are clients of the **same full extra** on their
own board. Indeed, if either blocker is monochromatic, it takes
both $x$ slots at the tip, forcing the same blocker for both.
They cannot both use $Z$. A singleton port missing the tip
would join the two middles. Including both paths then leaves at
most two other contacts. For a monochromatic blocker the two
middles each use the same missing port, one incidence apiece.
A singleton joining them is again impossible. If this port were
an ordinary projection with two edges it would be a path from
its own demand. The two middles would have to be its ends since
each has just one contact. But neither can be that demand.
The first edge of the client at that middle also has color $x$,
so it survives on the projecting guard's board, where only that
guard can touch its demand.

Charge the bonus to the full extra blocking the pair. Distinct
bonuses use disjoint pairs. If $D$ guards receive on both other
boards, ordinary receipts are at most $N+D+E$. There are $3N$
paths. Thus full extras counting bonuses, together with $f_Z+E$,
must pay at least $2N$.

## 3. Four charges on the exceptional board

Fix a full monochromatic extra $X$ on board 0. Let $f$ be its
number of clients and $b$ its bonuses. We claim

$$f+b\le4.$$

Group the clients by tip. Different groups occupy disjoint
vertices by §1. A singleton costs at least three ends of $X$.
A pair costs at least five unless each middle has just one
contact and the tip has two. There are twelve ends. Thus five
clients would force a pair of this last kind, since otherwise
they cost at least $5\cdot5/2>12$. A bonus also forces such a pair.

Call its middles $m,n$ and its tip $t$. The port missing $t$ has
to meet both middles. An edge joining them would clear the cut
around both paths, leaving at most one spare incidence at each
middle. So its edges are

$$mu,\qquad nv.$$

Every other client of $X$ meets $u$ or $v$. Assign it to one
of the ends it meets.

**Two other clients cannot use the same end.** Suppose two use
$u$. It must be their common tip. If $u=v$, take the original
two paths and $u$. A background blocker has only the two spare
slots at $m,n$ and a demand guard has only the two tips at $u$.

Otherwise take just the path through $m$ and include $u$, leaving
$nv$ outside. Write $j$ for the degree of $u$ in $X$. A background
blocker has at most one contact at $m$, none at $t$ and at most
$2-j$ at $u$. A demand guard must therefore block, using the
partner tip at $t$ and both tips at $u$. The two middles through
which it reaches $u$ are distinct and neither is $n$, so choose
one missing $nv$. Add it and the blocking demand. This middle has
at most $j-1$ spare contacts since its path is a client of $X$
and needs at least $3-j$ contacts of $X$ there. The only other
room is one slot at $m$ and at most $2-j$ at $u$. The sum is two,
a contradiction.

Consequently there are at most two other clients, proving $f\le4$.

**If the pair earns a bonus, there is at most one other client.**
Suppose there are two. Then $u,v$ are distinct and occupied.
Try the path through $m$ with $u$, then the path through $n$
with $v$. They retire the same guard. No room remains at $t$.
A demand guard cannot use a middle and cannot block at a single
vertex. A monochromatic background can use at most one contact
at the chosen middle and one at the new vertex. Indeed that
vertex already has an edge of $X$ and a client's last edge of
the opposite color.

Thus **$Z$ must block both trials**. Every singleton edge of
$Z$ must meet both $\{m,u\}$ and $\{n,v\}$, so it is internal
to their union. Take the union with $t$ and the common demand.
Both edges of the chosen port of $X$ are internal too. Each side
had at most four free slots before accounting for $Z$, which
takes three on each side. This leaves at most two and clears
the cut.

If there is any bonus, $f\le3$, and then $b\le1$. Otherwise
$f\le4$ suffices. This proves the claim.

## 4. The contradiction

On boards 1 and 2 each full extra takes at most three charges
including bonuses by the [monochromatic bound](TRIANGLE_FOUR.md#1-a-bound-on-a-monochromatic-board).
There are two such labels per board. On board 0 each of its two
full extras takes at most four charges by §3. Section 2 now gives

$$24\le2N\le4\cdot3+2\cdot4+3=23.$$

## 5. A star on the three singletons

This case is easier. On board 0 let $w$ touch all three edges
of $Z$. Two of them have the same color. Select the edge of
the other color, identify its ends and delete $Z$. At $w$ the
only possible remaining incidence has the selected color, and
we freed a slot of that color at the other end. Thus both color
bounds persist. Neither end is a demand. Discard loops. Every
clear cut lifts by undoing the identification.

All background labels are now monochromatic. The split count
gives paths, even allowing a lost second edge as a split.
The other boards are unchanged. At most **one label** is affected
besides $Z$, because just one incidence can remain at $w$.
Here we keep the old projection data on boards 1 and 2.

* If the affected label is a full extra, simply apply the
  monochromatic bound on each board. It still costs at most
  three charges per surviving board.
* If it is an ordinary guard, keep its three outgoing paths in
  the count but set aside both its projections as extra labels.
  When its own board is 1 or 2, the altered projection on board
  0 costs at most three including bonuses. Its original projection
  on the other unaffected board takes at most one and earns no
  bonus. When its own board is 0, its original projections on
  boards 1 and 2 take at most two clients **in total**, even for
  split guards, by the [proper projection test](TRIANGLE_MONO.md#5-one-monochromatic-extra-and-one-mixed-extra).
  Thus at most one bonus can be added.

All unaltered ordinary guards have the original paths on their
own boards. For them the ordinary pair test and common-tip
argument apply as before. A reserved slot at an original demand
in a projection test is still valid. A new incidence at the
identified vertex of that color could only replace an incidence
of $Z$ there, which was already forbidden at that demand on the
projecting guard's own board. The usual allowance of one ordinary
receipt per guard can even be kept for the guard set aside.
We obtain $2N\le6\cdot3+4=22$. This finishes the star case.

## 6. Independent selectors

At most 111 retained rows force, by the
[omission count](TRIANGLE_STARS.md#5-the-new-boundary), three
full terminal guards with the correct sixth colors, twelve
ordinary guards and three monochromatic full extras, one per
color. At most three rows remain. Selectors missing a port can
be silenced. A single three-use selector using all colors is
silent on all three boards. If it is monochromatic, it receives
at most one client on each of two boards by the
[three-singleton test](TRIANGLE_MONO.md#5-one-monochromatic-extra-and-one-mixed-extra).
Neither possibility can pay $24$ charges.

For clarity, we can use the same ordinary guards on all three
boards **before** minimizing. After deleting the two relevant
terminal guards, silence the third at its empty port. Keep the
remaining selectors, including those having an empty projected
port, when applying the singleton observation. There are four
demands. A shared guard would increase this number by the
[deletion rule](TRIANGLE_SATURATED.md#2-moving-the-demands),
and so would a guard consisting of three singleton edges.
Either increase forces thirteen ordinary guards after minimization,
costing at least $18+6(13+3)=114$ rows. The original twelve
ordinary labels use exactly the two colors other than their own
target. On any other board they are monochromatic and cannot
guard a demand. Thus the four demands per board already have
the required guards. The remaining two-color case is exactly
the theorem.

A trap in the independent selector case therefore needs **at
least 112 retained rows**. From $r\le3v-3$ and $r\le6s$ we get
**39 stationary triangles and 19 selectors**, hence **58
triangles**. At 58 the row count is 112, 113 or 114. The present
argument does not decide those cases or Conjecture 12.1.

## 7. What is checked

[TripleIsolated.lean](../proofs/bk9-core/TripleIsolated.lean)
checks the following implications.

* On the marked boards, the two enlargements at a shared far tip
  are impossible under the supplied incidence and reply data.
  For a bonus pair the two trial cuts force the singleton label
  and their union clears it. The assignment to the two far ends
  is injective. Summing over disjoint tip groups proves the
  four-charge bound.
* The minority-color projection forces a common tip under the
  stated noncoincidences. A singleton label cannot take both
  paths of a pair at a shared tip. The six-end charge count,
  the target choice, the two receipt counts, the degree bounds
  for contraction and the final numerical deductions are checked.

The construction of the local trials from paths, the preliminary
graph reductions, the assignment of bonuses and reservations,
and the translation from retained rows are paper arguments.
The proof uses the existing monochromatic bound and projection
calculations. The Lean statements take the corresponding data
as hypotheses. In particular the 112-row bound is **argued**,
not an end-to-end formalization of the graph theorem.

    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleMono TripleMixed TripleGrowth TripleFour TripleReplay TripleFive TripleStars TripleIsolated; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
