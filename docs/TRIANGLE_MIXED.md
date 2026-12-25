# The mixed selector on board zero

**Two extra selectors never suffice.** In the independent selector case
a trap needs **at least 105 retained rows and 54 triangles**.

We use the [three boards](TRIANGLE_GROWTH.md#4-three-colors). Each
target has at least four ordinary guards, one at each demand. A port
of a guard gives an edge from its demand and a second edge missing
the demand. Only the three first edges occur at that demand on its
board. All occurrences together use at most two slots per vertex
and color. A board is trapped if every choice of one port per label
connects the demands. We count the orders of the boards only through
the numbers of guards.

By [the common color argument](TRIANGLE_GROWTH.md#4-three-colors)
and [the monochromatic case](TRIANGLE_MONO.md), it suffices to treat
two six-use extras $X,Y$ with palettes $\{0\}$ and $\{1,2\}$.
On board $i$ erase color $i$. Only on board 0 can a background label
use both active colors, and the only such label is $Y$.

The proof has two parts. Removing two vertices deals with disjoint
edges. For paths the point is that $Y$ must spend its twelve edge
ends both on paths it blocks itself and on paths it helps other
labels block. A small local check supplies the costs.

[Five charges per selector](TRIANGLE_FAMILY.md) gives a strict
form of the count for arbitrary families and shortens the last
step of the path case here.

## 1. Three demands and two removed vertices

**Three-demand lemma.** Suppose every background label has a port
of size at most one and each of its nonempty ports is an edge or a
two-edge path. Three demands suffice for a clear cut.

First reduce split guard ports as in [the split argument](TRIANGLE_GROWTH.md#3-disjoint-edges).
Suppressing a vertex at a background label only changes a guard's
first edge. The remaining background ports are still connected.
Each cut in the guard-only argument puts at most two demands inside,
so three suffice there too.

Now start with any demand path and grow the cut as in
[the growth proof](TRIANGLE_GROWTH.md#2-growing-the-inside).
At most five live incidences remain inside. Whenever a background
label blocks, choose its single crossing edge, include its far end
and retire the label. The number of live incidences cannot increase.
A demand guard cannot block, by the five-incidence argument of
[the previous note](TRIANGLE_MONO.md#2-five-incidences-suffice).
Here the disjoint alternative never occurs. In the two path trials
the added middle has at most two spare incidences, so the argument
uses no color restriction and needs only two outside demands.
Thus we never have to move a second demand. This proves the lemma.

**Now suppose a port splits in our original problem.** This can
happen only on board 0. At least one split $dw,e$ of a guard $g$
must be supported by $Y$ at $w$. Indeed a monochromatic background
cannot supply three incidences at $w$. If all supports were demand
guards, $s$ splits would force at least $2s$ by the same split
argument. Hence $w$ sees $dw$ and exactly one edge of each port of $Y$.

Delete $d,w$ and their incident edges. **Both $g$ and $Y$ have become
background labels with one edge per port.** Every other background
label comes from a path guard on board 1 or 2. Its projection is
empty, an edge or a path on each port, and at least one port is
short because the three first edges use both colors. At least three
demands remain. The two removed vertices have no other incidences,
so the surviving demands and their guards are unchanged.

Take the clear cut given by the lemma. Keep the chosen ports. First
place $w$ beside its neighbor on the deleted edge of the chosen
port of $Y$. Then place $d$ beside its neighbor on the deleted edge
of the chosen port of $g$, which may be $w$ itself. All chosen
edges avoid the cut. This rules out every split.

## 2. Which labels can block a path?

Put a demand and a path $dmt$ of its guard inside. The remaining
labels have at most five incidences inside, so there is at most
one blocker. Under the assumption of a trap there is exactly one.
Call the path a *client* of this blocker.

On boards 1 and 2 the [five-incidence lemma](TRIANGLE_MONO.md#2-five-incidences-suffice)
says that the blocker is a background label. The same holds for
the enlarged cuts in that lemma, with one or two demands inside,
at least two outside and the chosen ports wholly inside.

**Here is the detail needed to use the lemma on board 0.** All
background ports except those of $Y$ are connected. In the notation
of the lemma, the only trial that can leave three spare incidences
at a new vertex $u$ is the disjoint trial $q_1u,q_2v$. Thus $k=Y$
and any further background blocker is monochromatic. In the
connected trials even a mixed blocker meeting $q_3,u,v$ on both
missing ports is impossible. The three vertices have room for six
incidences. Each missing port has to spend exactly one at each, so
one edge joins two of them and the other misses that pair.

For a starting cut with one demand inside, the common-tip argument
of the lemma works unchanged. Thus every initial path has a
background blocker. For a starting cut with two demands inside,
suppose three paths of a further guard have tip $u$ in the disjoint
trial. Each of their initial cuts must be blocked by $Y$, since
at most two incidences are left at a middle and $Y$ has the only
remaining incidence at $u$. Their middles must be distinct for
the same reason. Of the two ports of $Y$ that missed the old set,
one has the edge $q_1u$ and the other already meets $q_1,q_2$
and misses $u$. The latter would have to meet the three new middles
as well. Neither $q_1$ nor $q_2$ can be one of these middles since
both are full. Two edges cannot meet five distinct vertices.
This proves the needed extension.

For a monochromatic blocker, its color must be opposite to the last
edge of its client, and it must meet both $m,t$. In particular a
client whose two edges have different colors requires two contacts
at $t$ and at least one at $m$.

## 3. What a second client costs on board 0

Let $a$ be the number of ordinary guards on board 0 and $n$ the
number on boards 1 and 2 together. We have $a\ge4$, $n\ge8$.

An ordinary guard can receive at most one client on each of boards
1 and 2. This is the [ordinary pair test](TRIANGLE_MONO.md#3-testing-an-ordinary-guard),
now allowing the projecting guard to have arbitrary path colors and
vertex identifications subject to capacity. We drop the opposite-color
restriction on its own paths because they might be blocked by $Y$.
There are 1,686 shortages and 80 tight overlaps.

On board 0 an ordinary label $L$ projects from board 1 or 2. Its
own paths satisfy the opposite-color restriction. Here is the same
test, keeping track of the places where $Y$ could help.

* For two or three proposed clients choose one or two of them.
  Put their demands and paths inside, together with any whole
  projected port of $L$. If the paths share a demand, either
  port works for its guard. Keep cuts with at most five incidences
  remaining after removing $L$ and the chosen paths.
* Count unused slots per active color on that set. Reserve both
  slots of the projection color at the original demand of $L$
  and charge all proposed clients wherever present. Section 2
  ensures that an unchosen demand guard cannot be the blocker.
* A cut with fewer than three slots in each color requires $Y$.
  If it has fewer than three in total it is impossible. For a
  tight overlap as in the previous note, at least one test also
  requires $Y$. Otherwise the two common contacts force the same
  ordinary blocker. Its third port connects the private vertices
  by an edge or path. Taking the union and including any intervening
  middle gives a clear cut. The checker verifies that the union
  covers both clients, so both guards can be retired. The two tight
  tests each have exactly three slots in total.

The [checker](../research/blockers/channel_mixed.py) uses the
[shape enumeration](TRIANGLE_CHANNELS.md#3-three-paths-in-each-direction).
All 46 triples have an impossible cut. For pairs the outcome is

| Test | Pairs |
|---|---:|
| Fewer than three slots in total | 168 |
| Three slots at one vertex | 11 |
| Three slots distributed $2,1$ | 28 |
| Three slots distributed $1,1,1$ | 24 |
| Tight overlap | 8 |
| Four slots distributed $2,2$ | 2 |

Write $e$ for the number of ordinary labels receiving two clients
on board 0. **Reserve three incidences of $Y$ for each such label.**
For a three-slot test all three must belong to $Y$. At each vertex
used, all remaining slots are already occupied or reserved by $L$
and its own clients. In particular $L$ meets that vertex, since
every client meets $L$ at both ends of its last edge.

For the two $2,2$ tests the two vertices are the clients' tips.
Each has one incidence of $L$ and one of its client. If $Y$ takes
both slots at both, reserve any three. If it takes two at one and
one at the other, reserve these three. At the latter vertex there
can be only one further incidence. A different double receiver
would need both its own incidence and a client there to use this
half-filled pattern, or would need to account for all non-$Y$
slots in a full pattern. Neither is possible. This also explains
why full patterns for distinct labels cannot share a reserved
vertex. A path is a client of only one label.

## 4. Twelve edge ends

Write $f$ for the number of paths blocked directly by $Y$. For each
such path let $j$ be the number of incidences of $Y$ at its middle.
Since $Y$ has to meet all three ports across the cut, we can charge

| $j$ | At the middle | At the tip |
|---|---:|---:|
| 0 | 0 | 3 |
| 1 | 1 | 1 |
| 2 | 2 | 0 |

A middle occupies two incidences itself. A tip charged one needs
at least two incidences of $Y$ at that vertex, and a tip charged
three needs all three available incidences. Thus the degree bound
allows these charges simultaneously. They also avoid the reservations
of §3. Even at the half-filled vertex there is no room for a middle
and only one incidence of $Y$, too few for a charged tip. Hence

$$2f+3e\le12.$$

If $f=6$ then $e=0$ and $Y$ has degree at most two everywhere.
Indeed the first row of the table would spend an extra unit, and
without that row no vertex of degree three in $Y$ can spend all
three units.

## 5. Counting all three boards

Let $h$ count guards on board 0 receiving a client on each of the
other boards. Thus $h\le a$. For the $n$ other guards, receiving on
both other boards forces the [common-tip shape](TRIANGLE_MONO.md#3-testing-an-ordinary-guard).
Such a guard has all three paths mixed. The pair test in §3 gives
a cut with fewer than three slots for every proposed double on
board 0 from an all-mixed guard. Thus the two kinds of double
receipt cannot occur together.

The two mixed paths with common tip must have the same blocker.
They lie on board 1 or 2, so their blocker is monochromatic and
needs both slots at the common tip. It cannot be ordinary by §3.
Write $d_X,d_Y$ for the numbers of these pairs blocked by $X,Y$.
Let $p,g$ be the numbers of clients of $X,Y$ on boards 1 and 2.
The [two-board charge bound](TRIANGLE_MONO.md#4-testing-an-extra)
gives $p+d_X\le11$. The [proper projection bound](TRIANGLE_MONO.md#5-one-monochromatic-extra-and-one-mixed-extra)
gives $g\le2$, and $2d_Y\le g$.

Count the $3(a+n)$ paths by their blockers. The ordinary labels
receive at most $a+n+h+e+d_X+d_Y$ between them. The extras receive
$p+g+f$. Consequently

$$2(a+n)\le h+(e+f)+(p+d_X)+(g+d_Y)\le a+6+11+3.$$

Since $a\ge4$ and $n\ge8$, equality holds throughout. In particular
$a=h=4$, $f=6$, $e=0$.

**Equality is impossible.** Each of the $h$ guards must use both
colors on every port to block on both other boards. Choose the
color used just once at its demand. The three edges of that color
must meet a two-vertex set, the middle and tip of an incoming client.
Thus two of the guard's paths meet away from the demand.

At that common vertex each path and its blocker together need at
least two incidences, since even $Y$ now has degree at most two
and must hit both vertices. An ordinary blocker and its mixed client
together need at least three there, whether the contact is at the
middle or the tip. The two blockers would then have to coincide,
contrary to $e=0$ if either is ordinary. So both paths are clients
of $Y$. This gives $2h\le f$, or $8\le6$.

## 6. Back to independent selectors

Suppose there are at most 104 retained rows. By the
[terminal and background count](TRIANGLE_GROWTH.md#5-counting-the-selectors)
each terminal guard has six rows. There are exactly twelve ordinary
guards in the three reduced families and two further full selectors.
Any other labels use at most two rows altogether and are silent at
an unused port. A wrong sixth color at a terminal would give a fifth
demand on some board, requiring another full guard. Thus the third
terminal guard can be silenced after the other two are deleted.

Just after terminal deletion each board has four demands. They
cannot share a guard or have a guard with a short port, since a
shared guard increases the demand count upon deletion, and a short
port is impossible here as follows. The twelve reduced guards omit
their respective targets, and each uses both other colors. On a
different board it has only one active color and cannot guard.
Of the two extras, one is monochromatic and the other uses only the
two remaining colors. This is the only palette case left by
[the previous argument](TRIANGLE_MONO.md#5-one-monochromatic-extra-and-one-mixed-extra),
which uses only the fourteen full labels after silencing unused
ports. The mixed extra can guard only on board 0 and is full there.
If it guards there, exchange its name with the unused ordinary
guard for board 0. The resulting boards have exactly the form
treated above.

Thus at least 105 rows and hence 18 selectors are needed. The
three separate color capacities give $105\le3v-3$ for the number
$v$ of stationary triangles, so $v\ge36$. This gives **54 triangles**.
The independent selector restriction is still essential.

## 7. Verification

[TripleThree.lean](../proofs/bk9-core/TripleThree.lean) proves the
three-demand growth lemma on the marked boards of TripleGrowth.
The two support properties in `Linked` follow from a connected
port having at most two edges. `lift` verifies the two placements
in §1. [TripleMixed.lean](../proofs/bk9-core/TripleMixed.lean)
checks the supplied cut masks and proves the incidence and counting
inequalities, including the collision and local degree
calculation. At equality, `shared` sums the two distinct direct
clients per guard to prove $2h\le f$ under the contact and capacity
hypotheses. The graph reductions, completeness of the
profile and mask generation, and assignment of the charges to graph
incidences remain paper and Python arguments. The full result has
status **argued plus computed**.

    python3 research/blockers/channel_mixed.py --lean > /tmp/mixed.generated
    sed -n '/^-- BEGIN GENERATED$/,/^-- END GENERATED$/p' proofs/bk9-core/TripleMixed.lean |
      sed '1d;$d' | diff -u /tmp/mixed.generated -
    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleGrowth TripleMono TripleThree TripleMixed; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
