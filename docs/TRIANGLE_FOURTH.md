# What a fourth charge costs

**Result.** In the [simultaneous boards](TRIANGLE_SLACK.md#1-the-boards)
take at least four ordinary guards of each target, three full
monochromatic extras, one of each color, and one further selector
$Z$ with port sizes $2,1,1$. Some choice separates the demands on
some board, at every finite order. The proof uses the earlier
finite tests for projections of ordinary guards.

The point is to charge a full label for needing help. On the
exceptional board a full label can receive four charges. But to
get the fourth it must use an end of $Z$ at a vertex already
occupied by one of its clients. That end cannot also pay for a
client of $Z$ or for a second receipt on an ordinary projection.

This excludes **112 retained rows** in the independent selector
case. [The five-use argument](TRIANGLE_FIFTH.md) now leaves
only 114 rows at 58 triangles.

## 1. The bill

Use [the previous accounting](TRIANGLE_ISOLATED.md#2-where-a-second-receipt-goes).
A guard path $dmt$ is a client of the blocker of the cut around
its demand, middle and tip. A bonus pays for an ordinary guard
receiving on both other boards. A full extra's load is its number
of clients plus its bonuses.

Only a two-color $Z$ needs work. A monochromatic one costs at
most two on each of two boards by the [four-edge bound](TRIANGLE_FOUR.md).
For three colors, equal singleton colors leave only monochromatic
three-edge projections. Distinct singleton colors leave at most
one active board, with just three edges there, covered by
[the previous result](TRIANGLE_ISOLATED.md). A label with an
empty port can always be silenced.

Let board 0 retain both colors of $Z$. On boards 1 and 2 all
background labels are monochromatic. The four full appearances
cost at most twelve in all. Only if both singletons have color
$x$ and the double has one $x$ does $Z$ survive on a good board.
It then receives [at most one](TRIANGLE_MONO.md#5-one-monochromatic-extra-and-one-mixed-extra).

On board 0 let $X,Y$ be the full extras, with loads $p,q$.
Let $f$ count clients of $Z$ and $E$ count ordinary projections
receiving twice on that board. With $N$ ordinary guards and $D$
receiving on both other boards, ordinary receipts are at most
$N+D+E$. Charging one bonus for each of the $D$ leaves

$$p+q+f+E\ \ge\ 2N-13\ \ge\ 11.$$

Here is the contradiction when no vertex meets all three ports
of $Z$. We justify the inputs below.

* $p,q\le4$ and $f\le2$.
* Direct clients use two ends apiece and second receipts reserve
  three. If $f+E\ge3$ this takes at least seven ends. Four such
  charges would take at least ten.
* So $p=q=4$ and $f+E=3$. Each fourth charge wastes a different
  end. Only six of the eight ends remain.

## 2. Local cuts

We record the details also for **one star**, a vertex $w$ meeting
all three ports of $Z$. Section 6 deals with splits and multiple
stars first. Without a star, the [split count](TRIANGLE_GROWTH.md#3-disjoint-edges)
gives paths. Every initial cut has a unique background blocker.

**Why five contacts still suffice.** Use the
[two-trial proof](TRIANGLE_FAMILY.md#1-when-another-demand-intervenes)
with the [pair-or-triple correction](TRIANGLE_FIVE.md#1-what-the-replay-needs).
The only possible obstruction to that proof is a trial blocked
at its new vertex alone. This needs a disjoint port of $K$ with
an edge to the star. There are **two** missing ports of $K$,
each meeting both trial middles. If both are disjoint choose
one avoiding the star, since at most one nonstar incidence is
available there. If both are paths use both intervening vertices
as usual. For one path and one disjoint port, use the path trial
and the disjoint trial avoiding the star. Their new vertices
are distinct, since coincidence leaves at most one free contact
at the intervening vertex. Together with the third middle these
give the same three trials for $L$. Unions involving the path
trial keep that path inside. This proves the five-contact lemma
with one or two demands inside and at least two outside.

Except for a path ending at the star, a client needs its blocker
at both vertices. Middles are distinct, since two at one vertex
would force two different tips each blocking alone. Three tips
at one vertex would need the same remaining contact. For a
monochromatic blocker all three last colors would agree. For $Z$
one of its singleton ports misses the vertex and would have to
meet all three middles.

We will use the following simple observation repeatedly. If two
clients of $Z$ share a tip, any singleton missing it must join
their middles. Including both paths then clears the cut. Indeed
$Z$ takes at least four contacts at the two middles and tip
together (at most two can be at the shared tip), leaving at most
two. Thus **both singletons meet the shared tip**.

## 3. When a middle is a tip

This replaces the blanket exclusion of this coincidence in the
earlier notes. Following one edge of a port need not suffice if
the second edge continues the first.

Suppose a path through $r$ ends at the middle $m$ of another
path ending at $t$. First let $t$ be free of stars. The one
remaining contact at $m$ forces a common blocker $P$, with two
contacts at $r$ and at least two at $t$. Call its port at $m$
$A$. Both other ports $B,C$ must meet each of $r,t$. A singleton
among them joins $r,t$, clearing the cut with both paths inside.
This excludes $P=Z$. For monochromatic $P$ the first path uses
the opposite color twice, and the second is mixed.

We claim that **$P$ has only these two clients**. A port joining
$r,t$ by one edge already clears the cut since its other edge
misses both and $m$. If it joins them through a vertex $u$, put
both paths and $u$ inside. Only one contact at $t$ and two at
$u$ remain. By overlap a background label must occupy all three.
No further client can meet that port.

Otherwise both $B,C$ consist of disjoint edges. Choose one,
$ru,ts$, with $u$ not a star. Try the first path and $u$, leaving
$ts$ outside. Only the guard of the second path can block, using
its path through $m$ and two tips at $u$. If $P$ has two contacts
at $u$, add that demand and one of those tips' middles avoiding
$s$. Neither middle is $t$, and they are distinct. At most two
contacts remain. If $P$ has one contact at $u$, at least one
of the two tips needs $P$. Otherwise both need the same fourth
contact there. A different monochromatic blocker would require
both tips of the color already used by $P$ there, and $Z$ with
one contact cannot block a shared pair by §2. The middle of the
client of $P$ needs two contacts on the other ports, so cannot
be $s$. Adding it with the demand again clears the cut.

There is one variant if $t=w$ is a star. The incoming path
cannot use $Z$. Both singletons must miss $m$ to block the path
through $m,w$, so would both join $w,r$, clearing the union.
Thus the incoming blocker $P$ is monochromatic. Try the path
through $m,w$ with either singleton neighbor $a$ of $w$. By
five contacts the blocker must be $P$, using its one contact
at $m$ and two at $a$. Thus both $B,C$ meet every such neighbor.
On either port follow the edge from $r$. If it reaches a neighbor
directly, include both paths and that neighbor, retiring $Z$
via the singleton. Only one contact can remain. If it reaches
a neighbor via a middle, the two neighbors must coincide.
Indeed with distinct neighbors the port would have to meet
$r$ and both neighbors once each, with no room for a repeated
vertex among them. With coincident neighbors that vertex is
full and the intervening middle has at most two spare contacts.
Otherwise on both ports the edge from $r$ is disjoint from the
edge meeting the neighbors. As above its far vertex must carry
the same two tips of the second guard, so both far vertices
coincide. This gives two contacts of $P$ there. Add the guard
and a middle avoiding the unused edge. One end of that edge
is a singleton neighbor with at most one spare contact, and
the two middles are distinct. This clears the cut.

Consequently in counting any monochromatic label with three or
more clients, none of its middles is a tip or conversely. A label
with just two clients related as above earns no bonus from them.
Also no coincidence within a guard all of whose paths are mixed
is possible. These are the only restrictions needed below.

## 4. The two singleton edges

First count clients away from a star tip. A shared pair has
middles $m,n$, tip $t$ and singletons $ta,tb$ by §2. Both
$a,b$ miss the middles, and the double port must meet each middle.

Try the path through either middle together with either singleton
neighbor. Retire $Z$ and the chosen guard. At most five contacts
remain, including the other guard's possible tip at $t$. A
background blocker needs **one contact at the middle and two
at the neighbor**. Thus each middle has exactly one contact of
$Z$. The unique remaining slot there has color opposite to the
singleton used, so both singletons have the same color.

* A third client would have to use both $a,b$. If they are
  distinct one is its middle, but a singleton and two required
  background contacts leave only one slot. If they coincide
  there is no slot. Since each client meets a fixed singleton,
  three clients would force a shared pair. Thus $f\le2$.
* A bonus pair has mixed paths. At each middle the client takes
  one slot of each color, forcing its contact with the double
  port to have the singleton color. If one edge joins the middles,
  its companion misses both and the tip, and both paths clear
  the cut. Otherwise all four edges have the same color, impossible.

If one path of a prospective bonus pair uses a monochromatic
blocker, that blocker takes both slots of the first color at
the shared tip and must block both paths. As in the
[bonus argument](TRIANGLE_ISOLATED.md#2-where-a-second-receipt-goes)
it cannot be an ordinary projection. Thus all bonuses go to
full extras. The minority-color projection argument there only
needs the last observation of §3 about all-mixed guards.

**Reservations.** Use the [ordinary pair and triple tests](TRIANGLE_MIXED.md#3-what-a-second-client-costs-on-board-0)
with §2. Each second receipt reserves three ends of $Z$.
Charge each direct client twice at its middle if possible,
otherwise once there and once at its tip. A charged tip needs
at least two contacts there. This gives $2f+3E$ distinct ends
by the [previous accounting](TRIANGLE_ISOLATED.md#2-where-a-second-receipt-goes).
A possible third contact on two ports at a tip only gives more
room for this accounting.

Here is the detail about a star in the eight tight overlaps.
If both tests use a monochromatic blocker with a disjoint port,
try the two private edges separately as in the
[ordinary test](TRIANGLE_MONO.md#3-testing-an-ordinary-guard).
The only new possibility is a trial edge leading to the star.
Reserve the three star ends for that receipt. This cannot pay
twice. The unique outside edge at the star identifies the
private vertex at its other end. In each of the eight overlaps
the free color there is opposite the projection, and the
projection is the only background of its color there. Indeed
the vertex is either a client middle with one projection edge
and a first edge of that color, a client tip with two projection
edges, or the original demand with both slots reserved. Thus it
identifies the receiving label. No direct reservation at the star
can conflict, since the edge to it belongs to a full disjoint
blocker, not an ordinary projection. The
[projection checker](../research/blockers/channel_mixed.py)
checks these slot types.

## 5. A fourth charge

Fix one full monochromatic extra $X$. A label involved in §3
already has load at most two. Otherwise use the
[four-charge proof](TRIANGLE_ISOLATED.md#3-four-charges-on-the-exceptional-board)
unchanged. The shared far vertex in its collision argument is
occupied by two tips and cannot be a star. In the two disjoint
trials only **one** singleton is needed. If $Z$ blocks both, the
singleton has one end on either side and is internal in their
union. This gives $p\le4$.

Call the middles and tips of $X$'s clients occupied. Suppose $Z$
misses them and no edge of $X$ leads to a star. Then **$p\le3$**.
Here are details for applying the [three-charge proof](TRIANGLE_FOUR.md#2-following-one-edge).

* In the one-edge test and the tests for double groups the old
  vertices are occupied. A mixed blocker would have to block
  alone at one new vertex. The same holds when following an
  edge from the tip in the common-far-vertex proof for a bonus.
  The corrections there for continuing edges and the last
  singleton groups are given in [the revised argument](TRIANGLE_FOUR.md#3-four-clients-cannot-fit).
* In the very last test a **different** label can lead to the
  star. The repeated port in that test has two disjoint edges,
  and each of its two old contacts can be made a single contact
  by reversing along an edge of $X$ at that vertex. For either
  to escape the one-vertex argument its far end must be a star.
  The two disjoint edges cannot both reach the unique star.

Now suppose an occupied vertex has an end of $Z$. This end is
unavailable for §4. A direct middle would need two incidences
of its own path and a contact of $Z$ besides $X$ and its client.
A directly charged tip would need two contacts of $Z$ and a tip.
A fully reserved site accounts for every other slot by the
ordinary projection and its own clients or a demand restriction.
A partially reserved site needs a projection and a client besides
the reserved contact. None fits. Nor can a contact serve both
full labels, since each would require its own client and an edge.
This proves the two distinct losses used in §1.

## 6. Stars and splits

If a split occurs, use the [split suppression](TRIANGLE_FOUR.md#5-adding-the-four-use-selector-to-two-full-extras).
At most two original guards can have splits. Count each affected
guard's original projections on the good boards, allowing two
receipts and a possible common-tip bonus instead of one receipt.
All background labels after suppression are monochromatic.
Thus $2N\le18+1+2\cdot2=23$. The same bound works for a
color-preserving [star contraction](TRIANGLE_ISOLATED.md#5-a-star-on-the-three-singletons),
where at most one other label changes. Two stars allow such a
contraction because both singleton edges join the centers. Each center
loses at least three incidences, so at most two remain altogether.

Let there be just one star, without a split. A client not ending
there must meet both singleton neighbors. There is at most one
such client. Indeed a shared pair would have both singletons at
its tip with the star as their other end, and the trial of §4
needs two free contacts at that end. With distinct tips two
clients cannot both use the same neighbor by §3.

If a path ends at the star it is blocked by $Z$ there, and
occupies the only nonstar incidence. Charge this one path three
ends at the star. Those ends cannot have a reservation since no
other background meets the star. The remaining five ends pay
for at most two charges. To reach eleven we would need both
full loads four and two further charges. These require at least
five ends since at most one is direct, and both full labels
still need help at occupied vertices, a contradiction.

Otherwise $f\le1$. To reach eleven requires $f=1,E=2$ and
both full loads four, spending all eight ends. At most one full
label can have an edge to the star. The other must waste an end
at an occupied vertex, again a contradiction.

## 7. Scope and checks

The [omission count](TRIANGLE_STARS.md#5-the-new-boundary)
through 112 rows forces three full terminal guards with correct
sixth colors, twelve ordinary guards and three full monochromatic
extras. At most four rows remain. As in the
[three-use reduction](TRIANGLE_ISOLATED.md#6-independent-selectors),
keep all occurrences before minimizing. A four-use guard would
have two clean singleton ports, increasing the demand count and
forcing at least thirteen ordinary guards. Thus it can only be
an extra. This proves $r\ge113$ for **independent selectors**.
At 58 triangles the bounds $r\le3v-3$ and $r\le6s$ force
$v=39,s=19$. The remaining row counts are 113 and 114.

[TripleIsolated.lean](../proofs/bk9-core/TripleIsolated.lean)
now proves the four-charge lemma with one singleton and counts
reserved ends with a variable budget.
[TripleFourth.lean](../proofs/bk9-core/TripleFourth.lean)
checks the shared-tip trials on marked boards, the two-client
deduction, the local relay counts, the reverse-edge port argument,
the distinct-end inequality and the final count from the supplied
incidence and projection data. The last two lemmas check the
profile through 112 rows and the arithmetic at 58 triangles.
Constructing these data, including the untouched-label argument,
assigning reservations, reducing stars and splits and passing
from rows to boards are paper arguments. The 113-row bound is
**argued**, with finite projection checks. Conjecture 12.1 is open.

    python3 research/blockers/channel_mixed.py
    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleMono TripleMixed TripleGrowth TripleFour TripleReplay TripleFive TripleStars TripleIsolated TripleFourth; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
