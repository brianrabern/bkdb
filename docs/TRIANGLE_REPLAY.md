# Replaying a path inside a larger cut

**Theorem.** Take a finite [board](TRIANGLE_GROWTH.md#1-one-board)
with at least four demands. Suppose each background label has at
most two incidences at each vertex, counting all its ports together.
This holds in particular for monochromatic background labels under
the two-use bound.
If at most one background label has two edges on every port, some
choice disconnects the demands.

The two edges on a port may be disjoint. There is no bound on the
number of short labels. The proof needs no enumeration.

**The four-use case.** Let the two full extras have palettes
$\{0\}$ and $\{1,2\}$. If the four-use selector mixes 0 and 1,
**erase 1**. The ordinary guards for other targets project to one
color each. The second full extra projects to color 2 and loses
at least one edge. The four-use selector projects to color 0.
Only the first full extra can survive full. Apply the theorem.
For 0 and 2 erase 2 instead. This treats both placements of the
singleton colors, including two equal singletons.

More generally, two full extras and a further selector using at
most five edges and at most two colors never suffice. For four
edges we can even allow all three colors. See §5 for
the target choice and a consequence for independent selectors.

## 1. The small cut

Suppose every choice connects the demands. A cut separating demands
must have a *blocker*, a label with a crossing edge on each port.
Discard labels with an empty port. The
[split argument](TRIANGLE_GROWTH.md#3-disjoint-edges) gives paths
on every demand guard. Indeed a background label cannot have the
three contacts needed at the first neighbor of a split.
If there is no full background label we are done by growth.
Call the unique full one $X$.

Put some vertices inside and retire some labels, including precisely
the guards of the inside demands among the demand guards. For now
every retired label has a port wholly inside. Write $R$ for the
number of incidences of live labels inside, ignoring the demand
roots. In particular a live guard path contributes two at its
middle and one at its tip when those vertices are inside.

We use a version of the [five-incidence lemma](TRIANGLE_MONO.md#2-five-incidences-suffice).
With a demand inside, at least two outside and $R\le5$, a live
demand guard cannot block. We only use it with one or two demands
inside. Here is
the argument without any color hypothesis. It also works with
more demands inside as long as two remain outside.

### Why five suffice

First, no single vertex can supply a whole blocker. For a demand
guard apply the [overlap argument](TRIANGLE_GROWTH.md#the-overlap)
to the singleton with all labels live. It has at most four contacts.
That argument does not need a demand inside at the start. Each
trial puts the blocking demand inside and leaves another outside.
This disposes of the common-tip case at once.

Suppose a demand guard blocks. If a path has middle and tip inside,
add the demand and retire its guard. At most two contacts remain.
Otherwise every path has just one of these two vertices inside.
For each outside middle, try adding it with the demand. With $n$
outside middles the guard spends $6-n$ contacts, so there are at
most $n-1$ old contacts left. Each trial needs a blocker taking
at least one old contact and at most two new ones. Thus $n=2$ or
$3$ and the outside middles are distinct.

One label cannot block all three trials when $n=3$. A port missing
the old set must meet all three middles. One edge joins two. Add
that pair if the other edge misses it, and otherwise add all three.
This respects the port. When the blocker spends one old contact,
it fills every middle. When it spends two old contacts, the chosen
port uses at least two ends at the added pair or four at the added
triple. Either way at most two contacts remain.

Thus one label $K$ uses one old contact to block two trials at
$q_1,q_2$. If $n=3$, another label $L$ takes the other old contact
to block the third at $q_3$. All these middles are full. The two
ports of $K$ missing the old set each meet both middles exactly
once. Hence $K$ is a background label. An edge joining the middles
works by including both. There are two remaining possibilities.

* If these ports are paths through $u,v$, try both middles
  together with $u$, then both with $v$.
* If a port is disjoint, say $q_1u,q_2v$, try the two edges
  separately, leaving the unused edge outside.

In each trial include the demand and use an indicated path.
Only $u$ or $v$ offers new room. Neither can block alone.
So $n=3$ and $L$ must block both trials. Its two ports missing
the old set must each meet $u,v,q_3$. These are distinct since
$q_3$ is full and a repeated middle of the two paths through
$u,v$ would be full too. Thus $L$ is a background label, with
at most two contacts at each vertex. One missing port joins
two of the three vertices and its other edge misses that pair.
Combine just the corresponding two trials. The chosen port of
$K$ still works, including in the disjoint case. At most one
slot remains at each included vertex among $u,v$ and none
elsewhere. This is a clear cut.

### Growing from one path

Start with any guard path $dmt$, putting all three vertices inside
and retiring its guard. Then $R\le 4+4-3=5$. A short background
blocker can be retired by following its singleton edge. This spends
at least three old contacts and adds at most three new ones. So
$R$ never grows, and we reach $X$ in finitely many steps. If $X$
had already been retired, the same argument would run out of labels.
In particular, with $X$ retired and at least two demands outside,
we need **at least six** live incidences.

## 2. With three demands outside we need eight

Suppose $X$ has a port wholly inside and is retired. Suppose also
that three or more demands are outside and $R\le7$. Grow through
short background blockers until a demand guard $H$ blocks.

If $H$ spends at least six contacts, retire it by adding its demand
and at most one vertex of a path. At most $7-6+4=5$ contacts remain,
which is impossible. Otherwise some port spends only one contact.
Its tip $t$ is inside and its middle $m$ outside. Add the demand
and $m$. We have at most

$$7-3+2=6$$

contacts and need all six. Both spare incidences at $m$ must be
live. Here is the point of starting §1 at **any** path.

Start afresh with just this path of $H$ as the small cut. Keep
the six-contact cut as the large cut. The first blocker of the
small cut is a background label and must touch $m$, since it
can have at most two contacts at $t$. It is therefore live in
the large cut. In particular it cannot be $X$.

Follow its singleton in both cuts. In the large cut the new
endpoint must be outside, or retiring the label would leave at
most three contacts. The label spends at least three there and
can add at most three. Thus it spends exactly three and all three
new slots are live. In the small cut at most two old incidences
remain, so its next blocker must touch the new vertex. Again
this blocker is live in the large cut.

This repeats. Containment ensures the three contacts are present
in the large cut, even if the label does not block that cut.
Only the small cut has to force the move. We would keep retiring
distinct short labels forever. This proves the eight-contact bound.

## 3. Waiting for the second edge

Return to the first time $X$ blocks in §1. It spends at least
three of at most five live incidences. Some port has exactly one
inside incidence. Follow its crossing edge to $w$ and retire $X$.
Write $D$ for the two ends of the other edge of this port.

If $w\in D$, include the other end too. There are at most
$5-3+2+3=7$ live contacts, contrary to §2. Otherwise **leave
both ends outside**. With this one exception the retired ports
are wholly inside. We still have $R\le5$. Write $E$ for the
live incidences at the two ends together, so $E\le6$.

Grow through short background blockers. While we miss $D$, neither
$R$ nor $E$ can increase. If we reach it, include both ends at once.
The new count is at most

$$R+E-4.$$

The blocker spends at least three inside and one at the edge.
With three demands outside this gives at most seven, impossible.
So we must encounter a guard while waiting.

### Trials at a guard

Let the blocking guard spend $h$ contacts inside. On at least
$6-h$ ports the middle is outside and the tip inside. Divide
these trials into $a$ whose middle is on $D$ and $b$ whose
middle is off $D$. Thus

$$h\ge3,\qquad a+b\ge6-h,\qquad a\le2.$$

Each hit on $D$ uses two of its live incidences. A middle off
$D$ can be added with the demand, leaving the edge waiting and
at most $R-h+2$ live contacts inside.

We will use the following observation once we know that the
three tips of each guard are distinct. If both spare slots at
each of the $b$ middles are live after retiring the guard, then

$$b\le R-h.$$

Indeed the initial blocker in §1 meets both the middle and the
tip of each such path. Its contact at the middle shows that it
is live. The distinct tips therefore account for $b$ old live
incidences outside the guard.

### With two demands still outside

Two small states are impossible while waiting.

* **$R\le3$.** Reaching the edge gives at most $3+6-4=5$,
  impossible by §1. At a blocking guard $h=3$, so at least
  one middle misses $D$. Add it and the demand. At most two
  contacts remain, giving a clear cut with a demand still outside.
* **$R\le4$ and one end already carries a retired middle.**
  Here assume distinct tips. We have $E\le4$ and at most one
  live incidence at the occupied end. Reaching the edge gives
  at most four. At a blocking guard $a\le1$, so at least one
  middle misses $D$. Each such trial must leave at least three
  contacts. Hence $R=4$, $h=3$ and both spare slots at every
  such middle are live. But then $2\le b\le R-h=1$.

In these tests we grow through short labels before trying a guard.
The restrictions at the occupied end persist through this growth.

## 4. The first guard cannot intervene

We still have at least three demands outside and $R\le5$.
If $a>0$, add the demand with both ends of the waiting edge,
using a path through one of them. By §1 this requires

$$6\le R-h+E-2a\le 11-h-2a.$$

Thus $a=1$ and $h=3$ in this case. In all cases $b>0$.
Try any middle off $D$. By the first small-state test it must
leave at least four contacts. This forces $R=5$, $h=3$ and
two live spare slots at every such middle.

In particular every starting path in §1 had exactly five
contacts left. This part used **no** distinctness assumption.
Two tips of the same guard cannot coincide, since the second
tip would cost a fourth retired incidence at the starting pair.

Now if $a=1$, the trial off $D$ leaves a retired middle at one
end of $D$, contrary to the second small-state test. Thus $a=0$.
The three distinct tips give $3\le b\le R-h=2$. This proves
the theorem.

## 5. Choosing a target and counting triangles

With two full extras, a common palette color already works by
[growth](TRIANGLE_GROWTH.md#4-three-colors). For disjoint palettes,
choose a target from the two-color palette if there is one, and
otherwise from either singleton. These are two candidate colors.
Erasing either leaves at most one full background label, and
both projections are monochromatic. If a further short selector
has two colors, one of them is a candidate. If it has at most
three uses, even three colors cause no problem since erasing
any color leaves a vacant port in that case.

### The extra selector uses four edges and all three colors

Erasing either candidate color leaves at most three edges.
Unless a port is empty these are three singleton edges. The
theorem already applies unless all three meet at a vertex $w$.

In that case choose one of the three edges $wu$, delete this
label and identify $w$ with $u$. At most one other edge $wv$
was incident at $w$. The degree bound holds because $u$ has
lost at least one incidence. Any clear cut lifts with $w$ on
the side of $u$. Neither vertex is a demand.

* If $wv$ belongs to a background label, choose $wu$ of the
  same color, possible since a three-edge star uses both active
  colors. This preserves the color capacities. Discard a loop
  if one results. All remaining background labels are monochromatic.
* For an edge of a demand guard choose $u$ different from $v$.
  Only the total degree and the background bounds matter after
  this move. If all three choices end at $v$, the pair $w,v$
  is an isolated component. The edge $wv$ could then only be
  the second edge of a split. But no first neighbor of a split
  can be in this component. Thus no background label can support
  a split and the split argument already excludes it.

If $w$ has no other edge the identification is immediate.
This proves the claim for all four-use patterns.

The same argument works for a five-use selector with all three
colors if some candidate occurs twice or occupies the singleton.
Thus for two full extras and one five-use selector it remains
to treat the distribution $3,1,1$ with the two candidate colors
once each, both on double ports. They may be on the same double
port or on different ones. [Two stars force the same edge](TRIANGLE_FIVE.md)
handles both alternatives and weakens the two-incidence hypothesis.

### The new boundary

**A trap with independent selectors needs at least 107 retained
rows and 55 triangles.** Suppose there are at most 106 rows.
Use the [terminal deletion and minimization](TRIANGLE_SATURATED.md#2-moving-the-demands)
on each board and the [full-label count](TRIANGLE_GROWTH.md#5-counting-the-selectors).
The three terminal guards each cost at least five rows, the
ordinary guards cost six each and two further full labels are
necessary. If a terminal has only five rows, its
[five-row pattern](TRIANGLE_FREEDOM.md#what-can-block-a-single-terminal)
has three clean ports for **both** targets other than its own
color. Each of those two boards then needs at least five ordinary
guards. This costs at least $15+6(14+2)=111$ rows.

Thus all terminals are full. There are exactly twelve ordinary
guards and two full extras, leaving at most four rows. A sixth
terminal row of a different color from its terminal would give
a fifth demand for that target. Thus each sixth color agrees,
and on each board the third terminal guard has an empty port.
At most one further label has three or more rows. All other short
labels can be silenced. Apply the target choice above to the
reduced board. Labels lost in minimization can only remove
possible background blockers.
This contradicts the theorem.

Consequently the number $v$ of stationary triangles satisfies
$107\le3v-3$, and there are at least $\lceil107/6\rceil=18$
selectors. This gives $37+18=55$ triangles. The general
independent selector problem and Conjecture 12.1 remain open.

## 6. Verification

[TripleReplay.lean](../proofs/bk9-core/TripleReplay.lean) works with
the marked boards of [TripleGrowth](TRIANGLE_GROWTH.md#6-what-lean-checks).
It proves the singleton observation (`singleton`), simultaneous
growth (`replay`), the eight-contact
bound (`eight`), the waiting-edge argument (`drift`, `second`,
`first`), and the reduction from an actual two-edge port
(`splitPort`, `cross`). In `impossible` the first application of
`cross` rules out starting below five, and the second uses the
result for all paths. The theorem `target` gives a separating cut
on the specified board. The final arithmetic is in `boundary` and
`order`.

**Proof boundary.** The five-incidence lemma is the explicit
hypothesis `Five` under a trap. Its proof in §1 is on paper.
The translation to marked path boards,
exclusion of split guards, star contraction, target choice,
and terminal reduction are also on paper. In the strengthened version `Thin`
records the two-contact consequence of monochromaticity. The later
[star argument](TRIANGLE_STARS.md) needs only `ShortFree`, which follows
from `NoStar` and hence from `Thin`. It uses the weaker `Staged`
version of `Five` and proves the case with the full label live.

    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleGrowth TripleReplay; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
