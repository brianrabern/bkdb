# The two ends of the last singleton

**Result.** In the [simultaneous boards](TRIANGLE_SLACK.md#1-the-boards),
allow at least four ordinary guards per target, three full
monochromatic extras (one of each color), and one more selector
$Z$ with port sizes $2,2,1$. Some choice separates the demands
on some board. The order is arbitrary.

The new observation is that **every extra charge has to use
an end of the same edge**. If two charges use one end, the other
end needs two free contacts for a background blocker. So that
end cannot pay twice as well.

This raises the bound for independent selectors to **114 retained
rows**. At 58 triangles this leaves just the saturated case.
The argument uses finite tests on single projections. The scope
of the Lean checks is described in §8.

[Changing the fixed color at the neighbor](TRIANGLE_CASCADE.md)
now excludes the remaining saturated case in the original
independent selector problem.

## 1. How much is needed

Suppose all boards are trapped. Start with path guards. Section 7
handles splits and two stars. Use the [previous count](TRIANGLE_FOURTH.md#1-the-bill).
A path $dmt$ belongs to the guard of its demand $d$, with middle
$m$ and tip $t$. Its unique initial blocker receives it as a client.
On a board we call labels other than the guards of its demands
background labels. Count incidences before choosing ports.

Each ordinary guard has an allowance of one receipt. Charge a bonus
if it receives on both other boards. Count any receipt beyond the
first **on each board separately** as an additional charge on
that board. With $N$ ordinary guards there are $3N$ clients, so
the extras, bonuses and additional charges together must pay at
least $2N\ge24$.

A full extra appears on two boards. Allow three per appearance,
including bonuses. That gives $3\cdot2\cdot3=18$. The board
erasing the singleton color of $Z$ has no overrun. On the other
two boards we prove the following bounds, counting all help
given by $Z$ as well as its own clients.

| Surviving projection of $Z$ | Overrun |
|---|---:|
| Empty port | 0 |
| Monochromatic, at most five edges | 2 |
| Mixed, at most four edges | 2 |
| Mixed, five edges | 3 |

If five edges survive mixed, erasing either color leaves at most
one color. Thus the two overruns sum to at most five. This gives
$24\le18+5$, the desired contradiction.

## 2. The local rules

We use the [five-contact lemma](TRIANGLE_FOURTH.md#2-local-cuts)
with at most one star of $Z$. A star is a vertex met on all three
ports. With a demand inside, two outside, at most five live
contacts and retired ports wholly inside, a demand guard cannot
block. With a waiting edge we use only the indicated direct
tests. In particular a demand guard cannot block at one vertex
alone by [overlap](TRIANGLE_GROWTH.md#the-overlap). Once $Z$ is
retired no label can block at a single new vertex.

A client needs its blocker at both middle and tip, except when
the tip is a star. A monochromatic blocker has color opposite
the last edge. Two middles cannot coincide. If three tips
coincide, all three clients must use the same remaining contact.
A monochromatic blocker would force three last edges of one color.
For $Z$ each missing port meets all three middles once each.
One edge joins two of them. Put those two paths inside. The
other edge misses them and the common tip, and each middle is
full. This clears the cut.

**Middle and tip coincidences.** Use the [two-port proof](TRIANGLE_FOURTH.md#3-when-a-middle-is-a-tip)
with the following changes for a single singleton. Write the
successive middle and tip pairs as $r,m$ and $m,t$.

* Away from a star tip the same blocker is needed at $m$. If
  it is $Z$, any singleton missing $m$ joins $r,t$ and clears
  the union. Otherwise choose its edge $mb$ with the first
  path. Both $r$ and the old background slots at $m$ are full.
  Only the second guard can block, using two tips at $b$.
  Include its demand and $t$. At most one contact remains at
  each of $t,b$. Here $b$ misses $r,t$ since the singleton
  crosses both initial cuts.
* For a monochromatic blocker $P$, in the disjoint trial
  $ru,ts$ of the earlier proof, two tips at $u$ can now both
  need $Z$ with one contact there. Then **both** middles are
  full with the other two ports of $Z$. Choose one avoiding
  $s$ and add it with the demand. This is even easier than
  when a tip needs $P$. All other parts of that trial are unchanged.
* If $t$ is the star, an incoming client of $Z$ would force its
  singleton to join $r,t$, again clearing the union. Otherwise
  the trial through $m,t$ and the singleton neighbor $a$ forces
  the incoming monochromatic blocker $P$ at $m$ and twice at $a$.
  As before, the two ports of $P$ missing $m$ meet both $r,a$.
  A direct joining edge clears the cut. A joining path leaves
  at most three contacts, one at $a$ and two at the joining
  vertex. A background must take all three, so no further
  client can meet that port. If both ports are disjoint, the
  two trials out of $r$ force the same two tips of the second
  guard, hence the same far vertex. It is full with two contacts
  of $P$ and two tips. Choose a middle avoiding the unused edge
  as in the earlier proof.

Thus the incoming path in any remaining coincidence is unmixed,
and its monochromatic blocker has at most two clients. In the
star variant it has only the incoming client. In particular a
direct client of $Z$ cannot end at another middle. In counting
a full label of load above two we can use the disjoint tip
groups of the earlier proofs.

## 3. The singleton cannot carry a bonus

A guard receiving on both boards has three mixed paths. Its
minority first color forces two paths $dmt,dnt$ with a common
tip and the same ordered colors, by the [minority projection](TRIANGLE_ISOLATED.md#2-where-a-second-receipt-goes).
A monochromatic blocker takes both slots of the first color at
the tip, forcing the same blocker for both paths. An ordinary
path projection cannot do this, by the argument there. We now
exclude $Z$ as the blocker of both paths, even when $Z$ is
monochromatic. This is the main local step.

Call the path colors $x,y$ in order. Any singleton missing $t$
must join $m,n$, clearing the cut around both paths. Write the
singleton as $ta$, necessarily of color $x$. If this is the
only contact of $Z$ at $t$, both middles are full. Include both
paths and $a$. Only one old slot remains, of color $x$, and
$a$ already has an $x$ edge. No blocker is possible.

Thus $t$ has two contacts of $Z$. Try $m,t,a$ and $n,t,a$
with $d$. Each trial needs one background contact at the chosen
middle and two at $a$, all of color $y$. The same label $H$
must supply them. They use the same port $P$ at $m,n$ and the
other two ports at $a$. Each middle therefore has just one
contact of $Z$, of color $x$. These two contacts are on the
port missing $t$, since otherwise that port could not cross
both cuts. They cannot join the middles, since the union would
be clear. Write the two edges as $mu,nv$.

**Distinct neighbors.** If $u\ne v$, take $m,t,u$ with $d$,
leaving $nv$ outside, and try the other choice symmetrically.
No guard can use $m$ or $t$ and none can block alone at $u$.
Hence $H$ must also meet $u,v$ on both ports other than $P$.
If $a,u,v$ are distinct, either of those ports has an edge
joining two of the three. Its other edge misses that pair.
For $a,u$ use $mu$ with the first path and add $a$. For $a,v$
use the second path. For $u,v$ use both. Retire $H$ via the
joining edge. The two included neighbors have at most one spare
slot apiece and there is no other room.

If $a=u$ or $a=v$, the vertex $a$ is full. Choose the singleton
$ta$. If $P$ joins $m,n$ directly or through a vertex, include
both paths and this connection. At most two slots remain.
Otherwise take just the first path and follow the disjoint edge
of $P$ from $m$. Only one new vertex could block.

**Common neighbor.** Let $u=v$. This vertex is distinct from
$a$ by the two-use bound. Include both paths and $u$. At $m,n$
the only remaining contacts are on $P$, so $H$ needs both its
other ports at $u$. Now $u$ is full. The port $P$ must consist
of disjoint edges $mr,ns$, since a joining edge or path would
leave at most two contacts. Each other port of $H$ must be a
path from $u$ to $a$. A joining edge leaves at most one slot,
and in the disjoint case follow the edge from $u$ alone, leaving
only its new endpoint available.

Call the two intervening vertices $q_0,q_1$. They are distinct
and different from $r,s$ by color capacity. Each path from $u$
to $a$ leaves one spare slot at $a$ and two at $q_i$. Thus
a single further label $K$ must take all three. Try instead
$m,t,a,r$ with $d$, choosing $ta$ and $mr$. The only old slot
is the one at $a$ belonging to $K$, so $K$ must take two slots
at $r$ as well. The two ports of $K$ missing $a$ each meet
$q_0,q_1,r$ once apiece. One edge joins a pair. Include both
original paths, $u,a$ and this pair, choosing a path of $H$
through an included $q_i$. The joining edge works for $K$.
Only $r$, if included, has any room. This finishes the proof.

In particular a monochromatic short extra pays at most two,
by the [proper projection test](TRIANGLE_MONO.md#5-one-monochromatic-extra-and-one-mixed-extra)
for its direct clients and the exclusion of a bonus just proved.

## 4. Where the charges occur

On a mixed board count the following items.

1. Each direct client of $Z$ contributes one item.
2. Each second receipt of an ordinary projection contributes one.
3. Each fourth charge of a full monochromatic extra contributes one.

Call the last two kinds auxiliary. We need a slightly more precise
version of the [fourth-charge argument](TRIANGLE_FOURTH.md#5-a-fourth-charge).
For **each** singleton edge of $Z$, every item uses one of its
ends. Here are the details.

**Second receipts.** Use the [pair and triple tests](TRIANGLE_MIXED.md#3-what-a-second-client-costs-on-board-0).
The projecting guard may itself be on a mixed board, so allow
arbitrary colors and identifications on its three paths, subject
to capacity. The [extended test](../research/blockers/channel_mixed.py)
gives these counts before removing duplicate masks.

| Test | Pairs |
|---|---:|
| Fewer than three slots | 1390 |
| Three at one vertex | 20 |
| Two plus one | 34 |
| Three separate slots | 240 |
| Tight overlap | 80 |
| Two plus two | 2 |

All 278 triples have a test with fewer than three slots.
In a shortage of both colors or a tight test needing $Z$, take
one crossing contact on each port of $Z$. For a tight overlap
also allow the [private edge to a star](TRIANGLE_FOURTH.md#4-the-two-singleton-edges);
in that event all three contacts are at the star. The same
private-slot check holds in all 80 cases. The two tests with
four slots have the same two tips as before. A site of a
reservation is thus fully accounted for by $Z$, the projecting
label and its clients (including the original demand restriction),
or has one contact of the projection, one of a client, one of
$Z$ and one spare slot. In the two-plus-two case count the
actual contacts at a vertex even if one need not be reserved.

**Fourth charges.** The [two-far-end argument](TRIANGLE_ISOLATED.md#3-four-charges-on-the-exceptional-board)
gives at most four, since it only needs one singleton in joining
the two trials. If a full label $X$ reaches four, there is a
trial blocked by $Z$ **on vertices occupied by clients of $X$**.
Here and below the demand roots do not count as possible sites.

To check this, run the [three-charge proof](TRIANGLE_FOUR.md#2-following-one-edge)
assuming no such trial. In the one-edge test and in case 3 the
far vertex being tested is occupied. In case 1 a joining vertex
on a port through the two middles must be occupied if a third
client exists, since that client needs the port. In case 2 the
common far vertex is occupied by the third client. For the
bonus, the trial containing both middles and the common far
vertex thus forces a monochromatic blocker. In the last two
trials out of the common tip only that blocker can use the
chosen middle. Choose the port out of the tip avoiding a star
at the new vertex. There are two choices and a star has room
for at most one edge of $X$. If the other edge continues to
the full middle of the third client, include it too.
Finally, in the [reverse-edge argument](TRIANGLE_FOUR.md#3-four-clients-cannot-fit)
the two disjoint exits cannot both lead to the unique star.
These are all the trials using the color assumption. Thus in
the absence of a block on occupied vertices the load is at
most three. This strengthens the earlier loss of one unspecified
end to the loss of a contact on **every port**.

**Disjointness.** Two auxiliary items cannot use the same
singleton end. For second receipts this is the reservation
argument above. A fourth charge needs a full label and its own
client there, which cannot fit in one spare slot. Two fourth
charges require two labels, their distinct clients and $Z$.
A star used via a private edge has no room for a client and its
outside edge belongs to a disjoint blocker, so cannot also serve
an ordinary reservation at the star.

## 5. Two ends pay at most three

Fix a singleton $ab$. Assign each item to the end used in §4.
A direct client has precisely one end on its path. At a shared
site of a direct and an auxiliary item there must be two tips,
one from the direct path and one from the auxiliary label's
client, one contact of that label and just one of $Z$. Indeed
a middle would take two slots by itself, and a full reservation
leaves no room. Two direct paths at an end must share it as a
tip by §2. Three tips are impossible. So each end pays at most
twice.

Suppose $a$ pays twice. Choose one of its direct paths and
include $b$ using the singleton. Its middle and tip together
have **at most one contact for any further background blocker**.
If $Z$ has one contact at the tip, it needs two at the middle.
If it has two at the tip, the two tips fill the rest and it
needs one at the middle. The five-contact lemma applies, since
at most one partner tip, one old background slot and three
new slots remain. Thus the blocker needs **two contacts at $b$**.
This precludes two tips at $b$. Hence there are at most three
items. Moreover if $b$ pays for a direct path, it is its tip and
has just one contact of $Z$.

## 6. Two singleton ports pay at most two

Suppose three items survive. First assume no two direct paths
share a tip. There is at least one direct path. For either
singleton the two charges at one end must be a direct and an
auxiliary item. The direct path uses its tip there, with just
one contact of $Z$. The conclusion of §5 gives the same fact
for any direct path at the opposite end. Thus **each** direct
path, for **both** singletons, uses its tip with just one
contact of $Z$. This is impossible.

Now let two direct paths have common tip $t$ and middles $m,n$.
Every singleton meets $t$, since one joining the middles would
clear the union. There must be exactly two singletons $ta,tb$
and a double port. The [shared-pair trials](TRIANGLE_FOURTH.md#4-the-two-singleton-edges)
exclude a third direct client. They force one background label
$H$ at $m,n$ on the same port $P$, and twice at each of $a,b$
on the other two ports. The common label follows by fixing a
middle, then fixing a neighbor. The partners need not have
the same guard.

An auxiliary item has to use $a$ and $b$. If $a=b$ this vertex
is full. Otherwise the two contacts of $H$ and one of $Z$ at
each leave only one slot. For the auxiliary item to use that
vertex the remaining slot must be a client tip of $H$. Indeed
a fourth charge needs its own client, and the only partial
reservation has just one contact of the projection. With two
projection contacts a full reservation needs the client tip.
A restriction at the original demand reserves only the projection
color, whose slots are already filled.

If $P$ joins $m,n$ directly or through one vertex, include both
paths, $a$ and this connection, choosing $ta$. At most two
contacts remain at the joining vertex and at most one guard
contact at $a$. No background can block and overlap excludes a
guard. Otherwise $P$ consists of disjoint edges $mr,ns$. In
particular $H$ cannot then be an ordinary path projection. So
the item is a fourth charge, $a\ne b$, and a client of $H$
ends at $a$. Its middle must meet $P$ and cannot be $m,n$.
Say it is $r$. Choose the first path, $ta$ and $mr$, leaving
$ns$ outside. The path through $r$ ending at $a$ is now
inside as well. Include its demand and retire its guard if
necessary. At most two demands are inside. No slot remains at
$a$, at most one at $r$ and at most the partner tip at $t$.
This clears the cut and proves the two-item bound.

## 7. Reductions and the row bound

**Split.** A split forces a background star of $Z$ at its first
neighbor, by the [split count](TRIANGLE_GROWTH.md#3-disjoint-edges).
Choose a singleton there, delete $Z$ on this board and move
the first edge along the singleton, using its color. As in the
[earlier suppression](TRIANGLE_FOUR.md#5-adding-the-four-use-selector-to-two-full-extras),
only the slots at the nondemands are needed in the client tests.
All backgrounds are now monochromatic. The split count gives
paths. Thus only the one altered guard could have had a split,
since the star had just one outside incidence.

Set aside this guard's two original projections as extras,
keeping its one ordinary allowance. On two monochromatic boards
they cost at most two together by §3 and the three-edge test.
If one board is still mixed, the two projection sizes sum to
six. On a mixed board a monochromatic projection costs at most
four by the four-charge argument. On three edges it costs at
most two, since three clients would force a shared tip and a
singleton missing the tip, and the same reasoning precludes a
bonus. On the monochromatic board three edges cost at most one.
Thus even with the other mixed board the two projections together
cost at most four. Charge the excess of at most three to the
suppressed board. The other mixed board has at most four edges
of $Z$ and costs at most two by §6. With two splits on different
boards both become monochromatic and each set-aside guard costs
at most one beyond its allowance. In these counts a projection
set aside is charged its entire load, including any bonuses it
receives. A disjoint port there causes no difficulty in §2 or §4.

**Two stars without splits.** Both ends of the singleton are
stars. Contract it and delete $Z$ on this board. At most two
incidences remain in total at the merged vertex, so both color
bounds hold. Discard loops. Clear cuts lift by putting the original
vertices on the same side. A guard can only have a tip at a
star. If two tips arrive at the merged vertex their initial
paths would have no blocker there, impossible. Thus an altered
tip is still isolated from every other middle and tip of a
guard on this board. Its original guard can be counted as usual
on the other boards, since a shared pair cannot be lost.

For a foreign ordinary projection with one moved end, its
own incidence pattern on this board is unchanged: the merged
vertex was not already used by that projection. Neither star
can be its original demand, since the star uses two colors.
Thus the arbitrary-shape projection tests still apply. A guard
receiving on both boards still has the common tip identified
from its original minority projection, as the renaming is
injective within each projection. If *both* incidences belong
to one foreign projection, set aside just that appearance as
a monochromatic short extra. It costs at most two including
bonuses. Keep the ordinary allowance for the other appearance
and count any second receipt there as usual. No common-tip
bonus is needed for a guard counted on just one board. Full
extras can still be counted as monochromatic labels, even if
an edge disappears. Thus this contraction costs at most two.

**Rows.** Up to 113 rows the [omission count](TRIANGLE_STARS.md#5-the-new-boundary)
forces full correct terminal guards, twelve ordinary guards and
three full monochromatic extras, one of each color. The case
through 112 rows was [settled earlier](TRIANGLE_FOURTH.md).
A further five-use selector with an empty port is silent.
A shared guard or a guard with two clean ports would increase
the demand count, forcing at least $18+6(13+3)=114$ rows.
If the five-use selector itself guards a demand with just one
clean port, [move that demand](TRIANGLE_SATURATED.md#2-moving-the-demands)
along it and delete the selector on this board. It had all five
edges here, so only monochromatic proper projections remain
elsewhere. Now the usual twelve guards are in place and even
the bound $18+2+2<24$ suffices. In all other cases §1 applies.

Consequently $r\ge114$ for a trap with independent selectors.
At 58 triangles, $r\le3v-3$ and $r\le6s$ give exactly **39
stationary triangles, 19 selectors and 114 rows**. Every selector
uses all six slots. Each color has 38 pairs by $2p_i+1\le2v$.
Conjecture 12.1 remains open.

**The remaining palettes.** In fact the saturated case has
exactly twelve ordinary guards and four full extras. To see
this, perform the [demand deletions](TRIANGLE_SATURATED.md#2-moving-the-demands)
on each board until there are distinct full guards, keeping all
other labels. The omission count needs at least three full extras,
so at most thirteen ordinary guards are possible. If there are
thirteen, the three extras are monochromatic, one per color.
None of the thirteen guards can have been deleted on another
board, since its projection there is monochromatic and cannot
guard a demand. The only possible additional background comes
from the terminal guard on the board of its own color.
An incorrect sixth color increases the demand count by one
on the board erasing that sixth color. Thus at most one terminal
can be incorrect. Its own board has at most one five-edge
projection, which is either deleted or covered by the one-board
estimate above. The other boards have no overrun. This contradicts
$2\cdot13\le18+3$ even allowing the split case.

With twelve ordinary guards all terminal colors are therefore
correct. The four full extras have total palette size at most
six by [omissions](TRIANGLE_STARS.md#1-the-three-palettes).
At most two are mixed. If all four are monochromatic, all eight
surviving appearances must attain load three, since the required
24 equals their total allowance.

## 8. Verification boundary

[TripleFifth.lean](../proofs/bk9-core/TripleFifth.lean) checks the
following steps.

* On a marked board, a blocking trial meets a singleton end.
  Given the incidence records and the trial at a doubly charged
  end, the degree bound forces two background contacts at the
  other end. The resulting bounds are three items with one
  singleton and two with two singletons, using the supplied
  shared-tip trials in the latter case.
* The local forcing step and the three-neighbor contradiction
  in §3 are checked from their cut data. The pair masks from
  [TripleMixed](../proofs/bk9-core/TripleMixed.lean) pass the
  stronger test for an arbitrary projecting guard. The additional
  triple masks pass the shortage test.
* The ordinary receipt inequality, the two-board sum, the
  contradiction, the split cost, and the numerical profile and
  equality deductions are checked under the stated hypotheses.

These are local and conditional theorems. The graph-to-board
construction, provision of the trials and charge sites, case
reductions, and completeness of the projection enumeration are
paper arguments. The 114-row bound is **argued with local
computation**, pending end-to-end formalization.

    python3 research/blockers/channel_mono.py
    python3 research/blockers/channel_mixed.py --broad --lean
    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleMono TripleMixed TripleGrowth TripleFour TripleReplay TripleFive TripleStars TripleIsolated TripleFourth TripleFifth; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
