# Two single ports and a double

**Theorem.** In [the three-board problem](TRIANGLE_SLACK.md#1-the-boards),
allow the extra selector $X$ to have four edges distributed $2,1,1$
over its ports. The two edges on the double port may be disjoint.
At some target there is a choice disconnecting the demands, at every
finite order.

In particular a trap in the independent selector case needs **at least
95 retained rows**. The triangle bound stays at 49. The proof combines
a cut argument with two finite local checks.

[Growing a cut](TRIANGLE_GROWTH.md) now gives a shorter proof
without the local checks and handles both remaining multiplicities.
[Two singleton ports revisited](TRIANGLE_FOUR.md) studies a four-use
selector in the presence of two additional full selectors.

Recall the rules. Each demand has a distinct guard with three ports.
Each port gives a first edge from the demand and a second edge missing
it. If the edges are disjoint call the port split. Otherwise they give
a path with middle and tip. Each guard has a target color and its edges
use the other two colors. On the board of a given target erase all
edges of that color, including those of $X$. The board has at least
four demands, each incident only with its own three first edges.
All other guards project to one-color background links. Across all
edges and options each vertex has at most two incidences of each color.

Suppose every choice connects all demands on every board. Every cut
separating demands has a blocker, a label with a crossing edge at
each port. Ignore any label with an empty port, since we can always
select that port. In particular $X$ matters on at most two boards.

The [price inequality](TRIANGLE_SLACK.md#4-the-number-of-paths-needing-outside-help)
is the reason a local argument suffices. Keep $N$ ordinary guards
whose three ports are paths. Each path is a client of the blocker
of the cut around the demand, middle and tip. The blocker is unique
since the path uses three of eight incidences at the middle and tip.
Provided all clients blocked within the family are blocked by the
one-color projections of other guards, the number $F$ of paths
blocked outside the family satisfies

$$25F\ge7N.$$

We will keep at least eleven guards and have at most three outside
clients. This would give $77\le75$.

## 1. Enlarging a cut

We use the [enlargement argument](TRIANGLE_CHANNELS.md#2-a-demand-guard-cannot-block-another-demands-path)
with at most two demands inside, at least two outside and at most
five incidences left for other labels inside. Every port already
selected has **all** its edges inside. This last precaution lets us
enlarge the cut freely. First suppose all demand guards give paths.

A demand guard cannot block such a cut. Here are the details needed
for the doubled port. If a demand guard blocks, none of its paths
can have both non-demand vertices inside, since including its demand
would leave at most two incidences. If $n$ paths have an outside
middle $q_i$, at most $n-1$ incidences remain inside for further
labels. Including the new demand and any $q_i$ requires a blocker
meeting both the old set and $q_i$. The middles are distinct, with
at most two spare incidences each. Thus $n=2$ or $3$.

* If one label blocks all three enlargements, any port missing the
  old set meets all three middles. Two such ports are impossible.
  At most one can be disjoint, and the other would need a middle
  among three vertices each already hit by both ports. The blocker
  therefore takes both remaining old incidences. If the missing port
  is a path, include all three middles. If it is disjoint, one edge
  joins two middles. Include just these two and use the path through
  one of them. The other edge stays outside. In either case at most
  two incidences remain.
* Otherwise some label $k$ with one old incidence blocks the enlargements
  through $q_1,q_2$. Both its ports missing the old set meet both
  middles, exhausting them. A single edge joining them clears the cut
  by including both. In particular $k$ cannot be $X$, which has at
  least two single ports. Nor can it be a demand guard, since a path
  from its demand meeting both would use one as a middle. For two
  background paths $q_1u q_2$ and $q_1v q_2$ use the original argument.
  Including the ends and either middle leaves at most two incidences
  unless $n=3$ and the last old incidence belongs to the blocker of
  the enlargement through $q_3$. Its two ports missing the old set
  would each have to meet $u,v,q_3$. These are distinct, since a
  repeated middle would have no spare incidence. This is impossible
  by the same two-port observation above.

Consequently once $X$ has an internal choice, any required blocker
in this situation is monochromatic. We address split demand guards
in §3.

## 2. One client per board

Suppose the demand guards on a board offer paths and the other
background guards project from paths. **The extra selector cannot
block two path cuts on this board.**

Take two proposed clients, allowing two ports of the same guard.
Write $B_i$ for the middle and tip of client $i$. Each $B_i$ cuts
both single edges of $X$ and at least one edge on the remaining port.
Take one or both clients and the ends of any one complete port of
$X$. Put their union $S$ inside with the corresponding demands.
For a repeated demand choose either indicated port. With $j$ clients
included the number of incidences left for other labels is at most

$$4|S|-\sum_{e\in X}|e\cap S|-3j,$$

where the sum counts active edge occurrences. Keep this test when
the bound is at most five. By §1 a one-color guard must block.
For each color count the free slots in $S$ after charging $X$ and
**both** clients wherever present. Even an unchosen client belongs
to a demand guard, so none of its slots can help a background guard.

If neither color has three free slots, we are done. Call a test
*tight* when only one color can work and it has exactly three slots.
All three must be contacts of the same guard on different ports.

**Overlap.** Suppose two tight tests in the same color share two
free slots of that color, and their union has no room in the other
color. The two common contacts force the same blocker and the two
private contacts must use its same third port. They occur at different
vertices. Thus that port joins those vertices by an edge or a path.
Take the union of the tests, include their demands and add any middle
of this joining path. All free slots in the union belong to the blocker.
At most two remain at the new middle, giving a clear cut.

Here is the local enumeration, with one single edge fixed to color
zero by symmetry.

| Active edges at $X$ | Uncolored layouts | Feasible colorings | Too few slots | Overlap | Left |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 27 | 334 | 318 | 16 | 0 |
| 4 | 188 | 3,442 | 3,340 | 98 | 4 |

List endpoint identifications of the active edges, excluding loops.
Try ordered pairs of distinct middle and tip vertices cutting every
port. Each pair uses at least one endpoint, so two additional vertex
names suffice. Keep two pairs with repetition subject to degree four.
Factor out vertex names, edge reversals, interchange of the first two
ports, interchange of the two edges on the last port, and interchange
of clients. Try both colors on the remaining edges and on the four
client edges, charging a first edge only at its middle.

**The four remaining layouts.** The single edges form a two-edge
star. Both clients have the center as tip and have distinct middles
off the star. In one color the remaining slots are zero at the center,
two at each leaf and one at each middle. In the other color they are
zero at the center and middles, one at each leaf. Thus each of the
four choices of a leaf and a middle gives a tight test with the center.

The four triples force one guard. The contacts at the two middles
use the same port, and each other port meets both leaves. Some port
has only one active edge, since the guard's first edges use both
of its original colors. If that edge joins the middles, include the
center, both middles and one leaf, with both originating demands.
If it joins the leaves, include the center, both leaves and one
middle with its demand. Choose the single edge and an internal port
of $X$. At most two incidences remain. This proves the claim.

With no splits we now have $N\ge12$ and $F\le2$, as required.

## 3. The split region

On each board the [split count](TRIANGLE_SLACK.md#3-if-a-port-splits)
still works. A split $dw,e$ forces a support with three contacts at
$w$. Each ordinary support serves at most one split and has at least
two splits itself. If $X$ supports two splits its single edges join
the two centers, so choosing one of those edges gives the same clear
cut as before. Thus $X$ supports at most one. If $h$ ordinary supports
serve $s$ splits, $2h\le s\le h+1$, with $h=1$ requiring a third
split off the supporting guard. Hence there is at most one split and
$X$ supports it.

Let its guard be $g$, the split $dw,AB$, and normalize the target to
2 and the color of $dw$ to 1. The three contacts of $X$ at $w$ have
colors $0,0,1$. **Both single edges run from $w$ to ends of $AB$.**
Indeed, if one reaches $u$ elsewhere, include $d,w,u$ and choose
that single edge. A new blocker needs all three remaining incidences
at $u$, so it is a different demand guard. A first edge there would
allow its demand inside. Hence its second edges all meet $u$. As in
[step 3 of the split proof](TRIANGLE_SATURATED.md#5-the-two-edges-at-the-boundary),
two nonsplit choices would force their two middles to be joined by
$AB$ and allow both inside. This contradicts uniqueness of the split.

Include $d,w,A,B$ and choose a single edge. At most four incidences
remain at $A,B$. Section 1 applies with $g$ already chosen, so one
monochromatic guard $H$ takes at least three of them, on distinct
ports. It follows that

* at most one other incidence is available at $A,B$ together,
* if the single edges have the same color it is 0, they go to
  different ends and $AB$ has color 0. Otherwise the two colors
  would each have at most two free slots, or an end would be overfull.

Thus two boards cannot have splits. In that case the common single
edges would have color 0 and the same center, and both split guards
would need the same color-0 second edge between the leaves. Each
leaf would see three uses of color 0.

### Blocking a path on the split board

No ordinary path can be blocked by $X$ here. It misses $w$ and
would need both single edges at its vertices. There is just one
spare incidence at $A,B$ together at most, and a common leaf of
both singles has none, since it also sees $AB$ and $H$.

Nor can $g$ block it. Otherwise the path uses the spare incidence,
say at $A$, as its tip. Its middle $m$ has room for just two
contacts, so both nonsplit ports of $g$ end there with outside
middles $q_1,q_2$. Include $d$ and either $q_i$ with the client
cut. Only $H$ can block, since $m$ is full, the two single edges
cannot both reach this cut, and $q_i$ has at most two spare slots.
The middles must be distinct. Each port contacting $B$ must meet
both middles. These ports have just one incidence at $B$ each, so
each needs three incidences among the middles. Only four are available.
There is exactly one such port. Choose it and include $B,w$ and both
middles. This clears the cut.

For the enlargement through another demand guard in §1, the outside
middles miss $w,A,B$. Hence if $g$ occurs as a further blocker, its
split port can only meet the old set. Every port missing the old set
is then an ordinary demand path, as required in §1.

### The two projections of the split

Only when $AB$ has color 1 can a projection of $g$ have disjoint
edges. Then the singletons are mixed, $X$ is silent on both other
boards, and on the board with colors 1 and 2 the split port consists
of $dw,AB$. The first case of §1 already allows one disjoint port.
In its second case we must check whether $k=g$ could have this
port among its two ports missing the old set.

Both those ports must touch $q_1,q_2$, exhausting them. In
particular these vertices each have two incidences of color 1
from $g$. At $w$ only one is possible, since the other belongs
to $X$. Thus one of the middles is $d$. The other is an end of
$AB$, say $A$, with two color-1 contacts from $g$. The color-1
single edge of $X$ must therefore reach $B$.

Choose the split port, first including just the middle $d$ and
its partner $w$, then just the middle $A$ and its partner $B$,
in each case together with the original set and the demand being
added in §1. The unchosen edge of this port stays outside.
At either partner only two slots of color 2 remain. If $n=2$
the cut clears immediately. If $n=3$ the label blocking through
$q_3$ must also block both new cuts, using the last old incidence.
Neither partner can be $q_3$, which needs both a middle and two
blocker contacts. Both ports missing the old set would have to
meet all three of $w,B,q_3$, again impossible. This completes
the enlargement argument on all boards.

## 4. How much help can the split guard give?

Set aside $g$. Every path of a retained guard now needs a blocker
from another board or $X$. We bound the clients of $g$ on the two
other boards. First we record the only way $X$ can also have a client.

The board with colors 1 and 2 is silent for $X$, since at least
one singleton has color 0. For $X$ to matter on the board with
colors 0 and 2 both singletons must have color 0. Its active edges
there are $wA,wB$ and a single color-2 edge. The third contact
at $w$ on the split board used the other half of the doubled port.
The edges $wA,wB,AB$ fill color 0 at all three vertices. The
projection of $g$ on this board has no split, so §2 applies to $X$.

**If $X$ has a client here, $g$ has none here.** A client of $X$
must meet both single edges. It cannot have both its vertices in
$w,A,B$. Including those three and its demand gives a clear cut,
since $AB$ is the sole edge of its projected port and at most two
color-2 slots remain. Thus the client pair is $w,u$ with $u$ outside.
Its last color is 2. A client of $g$ must use an end of $AB$, say
$A$, in color 2.

Include $w,u,A$ and the demand of the client of $X$. The single edge
$wA$ is internal. By §1 a monochromatic blocker is required. Color 2
has at most one free slot at $w,u$ together, since the last edge and
the third edge of $X$ use three, and at most one at $A$. The only
possible color-0 blocker is $g$, using $AB$ and both color-0 slots
at $u$. Now $w,u$ are full.

Let $D$ be the far end of the color-2 edge of $X$ crossing $w,u$.
If $D$ is $A$ or $B$, include both $A,B$. The port $AB$ is internal
and at most two color-2 slots remain there. Otherwise include $D$
alone, choosing that color-2 edge. The port $AB$ stays outside.
A new blocker must take three incidences at $D$, hence be a demand
guard with all three paths ending there. Include its demand and
one middle. Unless that middle is $A$ or $B$, the port $AB$ still
stays outside and at most two spare incidences remain at the middle.
But three middles cannot fit at $A,B$ where only four color-2
slots were available. This proves the assertion.

### Checking the split guard locally

Here are full instructions for the second finite check.

1. Label $d,w,A,B$ by $0,1,2,3$ respectively. Try either color of
   $AB$. The first colors of the two other paths of $g$ are $0,0$
   or $0,1$ up to order. Try both last colors and all identifications
   of the four middle and tip positions. They avoid $d,w$. At most
   one tip can use $A,B$, which we may name $A$. Enforce the color
   capacities. This gives 146 shapes.
2. For a client on palette $x,2$, with $x=0$ or 1, try any ordered
   middle and tip cutting an $x$-edge on each port. The last color
   must be 2, the first either 2 or $x$. Charge all three incidences
   and try multisets with repetition. Reserve colors 0 and 1 at
   $d,w,A,B$ with one exception. If no other path of $g$ uses $A$,
   allow a first-color incidence there in the color of $AB$. Indeed
   the blocker must itself touch the client's middle in the blocking
   color, so this is the only possible first-color exception.
3. If $AB$ has color 0, at most two clients use palette 1,2. In all
   cases at most four clients fit, and 41 multisets have size four.
   For each of these try the cuts of §2 using one or two clients and
   a whole projected port of $g$ on palette 1,2. If a client uses
   the first-color exception at $A$, also try palette 0,2. This is
   safe since equal singletons would already fill color 0 at $A$
   together with $AB$, so the exception forces mixed singletons.
   In each tested projection $X$ is silent. All 41 multisets give
   a cut with at most five remaining incidences and fewer than three
   slots available in either color for a background blocker.

Thus $g$ has at most three clients. If $X$ has a client, $g$ has at
most two, all on the silent board. We have $F\le3$ and $N\ge11$,
which proves the theorem.

## 5. Consequence and verification

At 94 retained rows the [terminal count](TRIANGLE_SLACK.md#5-counting-stationary-triangles)
still forces the same 90 rows. Among the four remaining rows at
most one selector can use all ports. A selector with multiplicities
$2,1,1$ cannot guard a demand after the terminal deletions. Its two
clean ports would replace one demand by two, forcing a fifth full
guard on that board. The other possibilities were covered by the
three-use argument. Thus at least **95 rows** are required. At 95
the new possibility is $2,2,1$. The bounds of 16 selectors and
33 stationary triangles still give 49 in total.

[Python checker](../research/blockers/channel_double.py) and
[Lean file](../proofs/bk9-core/TripleDouble.lean). Run from the repository root.

    python3 research/blockers/channel_double.py --lean > /tmp/double.generated
    sed -n '/^-- BEGIN GENERATED$/,/^-- END GENERATED$/p' proofs/bk9-core/TripleDouble.lean |
      sed '1d;$d' | diff -u /tmp/double.generated -
    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleSlack TripleDouble; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'

Lean tries both colors on the supplied incidence lists, using one
base-32 digit per vertex. `all_colors` verifies the three outcomes
in §2 for every feasible coloring of those lists. `common_port` and
`single_edge` check the port identifications, `far_end` the opposite
end count, and `split_cuts` the supplied residual bounds.
`exclude` applies the previous price theorem to the three cases.

The reduction from graphs, the completeness of the layouts and
cut masks, the enumeration of split clients and construction of the
price data remain outside Lean. The result is argued plus computed.
