# Two full labels on every board

**Board lemma.** On a finite [degree-four board](TRIANGLE_GROWTH.md#1-one-board)
with at least four demands, if every choice of ports connects the
demands, at least two background labels have two edges on every port.

There is no color hypothesis. A label may meet the same vertex on
all three ports. The key is to remember **how that vertex entered
the cut**.

## 1. The three palettes

For each target delete its color, then use the
[terminal reduction](TRIANGLE_SATURATED.md#2-moving-the-demands).
Let $F$ consist of the six-use selectors other than the three
terminal guards and the ordinary guards of the three reduced boards.
Include selectors using all three colors. Write $P(l)$ for the
original palette of $l$.

Each target $z$ needs **two distinct** members of $F$ omitting $z$.
Indeed a full background label on that board uses all six slots and
misses $z$. Terminal guards use every color. Ordinary guards omit
precisely their own target, on whose board they are guards.
Thus the board lemma gives

$$6\ \le\ \sum_{l\in F}(3-|P(l)|).$$

Three selectors can supply six omissions only if all three are
monochromatic, one of each color. This rules out all the
[remaining families](TRIANGLE_FIVE.md#3-the-row-count-and-equality)
at once. The table just illustrates the count.

| Palettes | Total omissions |
| --- | ---: |
| $\{0\},\{0\},\{1,2\}$ | 5 |
| $\{0,1\},\{1,2\},\{2,0\}$ | 3 |
| One triple and two disjoint nonempty palettes | at most 4 |

In particular **any mixed palette in $F$ requires at least four
members of $F$**, at every order. The argument up to here needs
no enumeration.

## 2. Reducing to paths

Call a background label short if some port has fewer than two
edges. A star is a vertex met by all three ports of one label.
A clear cut has a port of every label avoiding the cut, with
demands on both sides. Suppose no such cut exists and at most
one background label is full. Count all incidences with multiplicity
before choosing ports. Allow the second edge of a guard port to
be absent.

Discard backgrounds with empty ports. If a short background has
a star at $w$, choose a singleton port $wu$, delete the label
and identify $w,u$. Neither end is a demand. The new degree is at
most $(4-3)+(4-1)=4$. Discard loops and keep parallel occurrences.
Every clear cut lifts. Repeat. We need only the total degree bound
after identification, so there is no need to preserve colors.
No new full label can arise.

If any guard port is split (its two edges are disjoint, or the
second is absent), the [split count](TRIANGLE_GROWTH.md#3-disjoint-edges)
forces some split $dw,e$ with a background star at $w$. Indeed,
if every split were blocked by another guard, each would require a
distinct guard having at least two splits. The count works with
three demands, since its test cuts put at most two demands inside.
An absent $e$ cannot spoil any of its tests.

This star must be the sole full label $X$. The first edge $dw$
and the three incidences of $X$ exhaust $w$. Delete $d,w$ and
their incident edges. The guard of $d$ becomes a short background
label, as does $X$. At least three demands remain. Suppress short
stars again. The split count now gives paths, and the all-short
case of §3 gives a clear cut. Undo the suppressions. Put $w$
beside the neighbor on the chosen port of $X$, then $d$ beside
the neighbor on the chosen port of its guard. This lifts the cut,
a contradiction.

It remains to handle guard paths $dmt$ with no short background
star. The sole full background $X$, if present, can have arbitrary
stars.

## 3. Which five-contact lemma is needed?

Use [replay](TRIANGLE_REPLAY.md#1-the-small-cut). A retired label
has a chosen port wholly inside, except when we explicitly leave an
edge waiting. Write $R$ for the number of live incidences inside,
ignoring the demand roots. We use the five-contact lemma with a
demand inside, at least two outside, and no edge waiting.

**When $X$ is absent or retired**, the
[old proof](TRIANGLE_REPLAY.md#why-five-suffice) with the
[three-trial correction](TRIANGLE_FIVE.md#1-what-the-replay-needs)
applies. Only live labels are tested as blockers. A short background
cannot block a singleton. A demand guard cannot do so either, by
[overlap](TRIANGLE_GROWTH.md#the-overlap) with all labels live
and at most four incidences. Thus at $R\le5$ no guard can block.
Following a singleton port of a short blocker spends at least three
and adds at most three. It follows that $R\ge6$. In particular if
all backgrounds are short we can start at any guard path with
$R\le5$ and obtain a contradiction even with just three demands.

**First prove exactness.** Every initial path leaves exactly five
live contacts after retiring its guard. To see the order of the
argument, suppose one leaves at most four. Until $X$ blocks,
overlap alone excludes guard blockers. After retiring $X$ we have
the six-contact bound just proved. With three demands outside we
even need seven. Otherwise grow to a guard blocker and add its
demand. If it spends at least six, completing one path adds at
most four contacts. If it spends less, some port has just its tip
inside, and adding its middle adds at most two. Either way at most
five remain with two demands outside.

At the first block by $X$ follow a port with one inside incidence.
If its edges meet, including both leaves at most $4-3+2+3=6$.
Otherwise leave the second edge waiting. Now $R\le4$ and its
two ends have at most $E=6$ live incidences together. Following
short blockers until we reach that edge leaves at most $R+E-4\le6$.
If a guard intervenes first, a trial through an end of the edge
leaves at most $4-3+6-2=5$ with two demands outside. A trial off
the edge leaves at most three while waiting. The
[first small-state test](TRIANGLE_REPLAY.md#with-two-demands-still-outside)
excludes this. None of these steps uses the five-contact lemma
with $X$ live. Exactness in particular makes the three tips of
each guard distinct.

**Now let $X$ be live.** Suppose a guard $H$ blocks with $R\le5$.
Write $h$ for its cost and $n$ for the number of outside middles,
counting ports. Then $h\ge3$ and $n\ge6-h$. For each of those
middles try adding it with the demand, retiring $H$. Its tip is
already inside.

Both spare contacts at each trial middle must be live. Otherwise,
with at most one new contact, the trial blocker needs both old
contacts. Thus $h=3$, all three middles are outside, and the same
label must block all three trials. The middles are distinct since
each needs a new contact. Take a port of this blocker missing the
old set. If two middles miss the same edge of the port, take them
together. Otherwise each edge meets at least two middles, so take
all three. The port is clear and at most two other contacts remain
in either case.

Start afresh at the path of any trial. A blocker of this path
must meet its tip, since at most two contacts remain at the middle.
It must also meet the middle. Otherwise it blocks the tip alone,
which only $X$ could do. But $X$ would then spend three contacts
in the old set in addition to the guard's three. So this blocker
is live in the original trial, by fullness at the middle. Charging
one contact at each distinct tip gives

$$6-h\le n\le R-h\le5-h,$$

a contradiction.

## 4. Why the full star is harmless

After exactness, the [rest of replay](TRIANGLE_REPLAY.md#2-with-three-demands-outside-we-need-eight)
uses clearance of a singleton only at a tip of a live guard in the
larger cut. This happens when starting a smaller path inside it,
and when charging the distinct tips in the waiting-edge tests.
At later steps of the smaller cut there are at most two old live
contacts altogether.

Call an inside vertex covered if it has at most two incidences
of $X$ or has an incidence of a retired label other than $X$.
At a covered tip of a live guard a star of $X$ would require
at least $3+1+1=5$ incidences. So such a tip always suffices.

The initial path is covered by its guard. Each vertex reached by
following a short label or a guard is covered by that label on
retirement. Only vertices introduced by $X$ itself need checking.
The equality cases do the work.

* When the two edges meet, the bound $5-3+2+3=7$ must be tight
  before the [eight-contact argument](TRIANGLE_REPLAY.md#2-with-three-demands-outside-we-need-eight)
  needs a singleton. The new vertices then use at most two and
  one incidences of $X$ respectively.
* When the second edge waits, reaching it by short labels gives
  $R+E-4\le7$. Equality requires $E=6$, so each end has three
  live contacts besides $X$. The first new vertex must also have
  added three live contacts to keep $R=5$.
* If a guard intervenes while waiting, the first off-edge trial
  must leave at least four contacts by the small-state test.
  This again requires $R=5$ before the trial. Hence the first new
  vertex has three live contacts besides $X$. The trial middle is
  covered by the guard, including in the second small-state test.

These are exactly the uses of coverage in replay. Thus the
[eight-contact and waiting-edge arguments](TRIANGLE_REPLAY.md#4-the-first-guard-cannot-intervene)
go through, proving the board lemma.

## 5. The new boundary

Suppose there are at most 110 retained rows. By §1 we need at
least three further full selectors. If a terminal guard has only
five uses, the [terminal count](TRIANGLE_REPLAY.md#the-new-boundary)
requires at least $15+6(14+3)=117$ rows. Thus all three terminals
are full. We have exactly twelve ordinary guards, since a thirteenth
would cost $18+6(13+3)=114$. In particular the sixth color of
each terminal is correct, and the third terminal guard has an
empty port on each target board. Exactly three further full
selectors remain. They are monochromatic by §1.

The $18+6(12+3)=108$ accounted rows leave at most two rows.
Every remaining selector has an empty port and can be silenced.
The [monochromatic client bound](TRIANGLE_FOUR.md#5-adding-the-four-use-selector-to-two-full-extras)
would give $12\le3\cdot3$, impossible. This last step uses the
earlier local projection tests.

Thus a trap with independent selectors requires **at least 111
retained rows**, hence at least 38 stationary triangles and 19
selectors, or **57 triangles**. At 57 we have at most
$3\cdot38-3=111$ rows. The same count forces three monochromatic
full extras and exactly one further active selector with one use
on each port. Three colors would silence it on every board. One
color gives at most one client on each of two boards by the
[three-singleton test](TRIANGLE_MONO.md#5-one-monochromatic-extra-and-one-mixed-extra).
There is no common-tip bonus for a label with at most one client.
This would give $24\le 3\cdot 6+2$. Thus the three spare rows
must use **two colors**, and the selector matters on just one
board. [A selector visible on one board](TRIANGLE_ISOLATED.md)
now rules out this configuration and raises the bound to 58 triangles.
Conjecture 12.1 remains open.

## 6. Verification boundary

[TripleReplay.lean](../proofs/bk9-core/TripleReplay.lean) carries
the invariant §4 through replay and both waiting states. The
hypothesis `Staged` separates the two uses of five contacts.
[TripleStars.lean](../proofs/bk9-core/TripleStars.lean) checks
the pair-or-triple argument, the live case of §3, the path-board
theorem, the three-demand fallback, the degree bound at an
identification, and the two restorations. It also checks the
two-candidate implication, omission count, exclusion of any mixed
palette among three selectors, and the row and triangle arithmetic.

The five-contact lemma with no live full background is a paper
input (`After` or `Five`). The graph constructions, split count,
and passage to the reduced boards (`Reduced`) are on paper.
Only targets with at most one candidate need such a reduction.
The terminal accounting and the earlier monochromatic bound are
inputs to `rows`. The 111-row result is therefore **argued**.
The arithmetic at 57 is checked by
`boundary`. The restriction to two colors on the last selector
uses the earlier tests on paper.

    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleGrowth TripleReplay TripleFive TripleStars; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
