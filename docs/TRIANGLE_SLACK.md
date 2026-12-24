# One extra selector with three uses

The [three-board argument](TRIANGLE_CHANNELS.md) counted three paths per
guard in both directions. An extra selector can block a path without
sending out a path of its own. How much help is really needed?

**Result.** Allow one extra selector with one edge per port. Even
allowing a guard's two edges to be disjoint, the demands cannot stay
connected under every choice on all three boards, at any finite order.
In the [independent selector problem](TRIANGLE_FREEDOM.md) a trap now
requires **94 retained rows and 49 triangles**.

There are two parts to the proof. A cut argument limits the extra
selector to three paths. A local calculation shows that at least four
are needed. The latter uses integer weights found by linear programming.
The proof can be checked without a linear programming solver.

## 1. The boards

Use the [path problem](TRIANGLE_CHANNELS.md#1-the-path-problem) with two
changes.

* Each guard still has a target color, its own demand and three ports.
  A port consists of an edge from the demand and a second edge missing
  the demand. Both colors differ from the target. For now the two
  edges may be disjoint. Call such a port *split*.
* Add a selector $X$ with three edges, one per port, subject to the
  same global bound of two incidences per vertex and color.

Erase edges of the target color to obtain a board. Each board has at
least four demands with distinct guards. Its only edges at each demand
are the three first edges of its own guard. A port made empty by
erasure lets us ignore its selector on that board. In particular $X$
can matter on at most two boards. If its edges use two colors it can
matter on just one.

Suppose every choice connects the demands on every board. A cut
separating demands must be blocked by a selector with a crossing edge
on every port. When all demand guards offer paths, the cut around a
demand and one of its paths has a unique blocker. It cannot be another
demand guard by [the enlargement argument](TRIANGLE_CHANNELS.md#2-a-demand-guard-cannot-block-another-demands-path).
That argument also allows $X$ in the background, since a single edge
is among the permitted options. Call the path a *client* of its blocker.

We use the same enlargement argument once with a larger starting set.
It works unchanged if the set contains at most two demands whose
guards have internal choices, there are at most five incidences left
for other guards, and at least two demands remain outside. Indeed, a
new demand guard meeting the set on all ports either has an internal
choice after adding its demand, or uses at least $6-n$ incidences there
for $n$ outside middles. The same bound $n-1$ then holds for the
remaining incidences. The rest of the argument uses only this bound
and the two spare incidences at each outside middle.

## 2. What three single edges can block

First suppose there are no split ports. We claim that $X$ has **at
most three clients in all**.

Write $B=\{m,t\}$ for the middle and tip of a client. All three edges
of $X$ cross $B$. Work first on one board where all three survive.

* If a vertex sees all three edges, at most one client can use that
  vertex, since it has at most one incidence left. A client avoiding
  it must contain all the other ends. If there are two such ends they
  have at most five incidences left between them, enough for at most
  one client. If there is just one it too sees all three edges.
* Otherwise there are at most five endpoints, since three disjoint
  edges cannot all cross $B$. With five, the common endpoint of the
  two adjacent edges must be in $B$ to leave room for the disjoint
  edge. It has room for at most two clients. With at most four endpoints,
  both members of $B$ must be endpoints and each client consumes three
  incidences there. At most $16-6=10$ are available.

This proves the claim unless $X$ is monochromatic, say of color $x$.
Then the three-edge star is impossible. Three endpoints would force a triangle,
which has no cut crossing every edge. This leaves four or five
endpoints.

### Four endpoints

Let the two active palettes be $x,b$ and $x,c$. A client on the first
board has last color $b$, by the [opposite-color rule](TRIANGLE_CHANNELS.md#3-three-paths-in-each-direction).
If three clients occur on one board, take all four endpoints and their
distinct originating demands, at most three. We can choose an internal
path at each, and any edge of $X$. Just one incidence remains for
other guards, so the cut is clear. Thus four clients require two on
each board.

Take the same cut for the two clients on the first board. At most
four incidences remain. The enlargement argument excludes a demand
guard as blocker. A monochromatic blocker must use $b$, since $X$
has used six of the eight $x$ slots. If $a$ of the two clients have
first color $x$, the clients use $6-a$ slots of color $b$. Thus
$6-a+3\le8$, giving $a\ge1$. The same holds on the other board, so
each uses exactly one of the last two $x$ slots. All slots on the
first board are now accounted for. In particular, the blocker has
exactly three incidences inside, one per port.

Shrink the cut to one client, its demand, and the other end of one
chosen edge of $X$. Only that same blocker could block the cut.
The other client contributes only its one port inside the original
four endpoints. Both outside ends of $X$ are available as choices,
so all three contacts of the blocker would have to lie in $B$.
The client's last edge has already used two of the four $b$ slots
there. This is impossible.

### Five endpoints

The common vertex has spent both $x$ incidences. Two clients on
the same board must use it as their tip, since a middle and a tip
would require three further incidences.
Their middles must be distinct, since two middles use four incidences
before counting $X$. So the middles are the ends of the disjoint edge.
Choose that edge and take the cut around these three vertices and the
originating demands. The clients use six incidences and $X$ four.
Of twelve incidences at most two remain, a contradiction. This finishes
the claim.

## 3. If a port splits

The [split-port proof](TRIANGLE_SATURATED.md#5-the-two-edges-at-the-boundary)
still applies with one possible exception. For a split port $dw,e$
the cut around $d,w$ forces three contacts of one other label at $w$.
Call this label its support. A one-color label cannot do this.
The earlier proof shows that each ordinary support is a demand guard,
supports at most one split and has at least two splits of its own.
These arguments at $w$ use only the degree bound and the two-edge
ports of the supporting guard.

The exception is a star of $X$ centered at $w$. It requires two colors,
so the other two boards have no splits. It cannot support two splits
on this board. Their centers are different, since a center has room for just
one edge outside the star. They would have to be joined by
three parallel edges. Include both centers and their originating demands
and choose the indicated split ports, or one of them for a common
demand. The second edges miss both centers by capacity. The cut is
clear.

Consequently, if $h$ ordinary guards support $s$ splits on this board,
$2h\le s\le h+1$. For $h=1$ there would have to be a third split,
since a guard cannot support its own split. Thus there is at most
one split. Suppose it occurs at guard $g$, on port $dw,e$, with $X$
centered at $w$.

**Every other end of the star lies on $e$.** Otherwise choose a star
edge $wu$ missing $e$ and include $d,w,u$. All three remaining
incidences at $u$ must belong to a demand guard different from $g$,
one per port. A first edge to its demand would give a clear cut by
including that demand. Hence the three second edges meet $u$.
As in step 3 of the split-port proof, each nonsplit port would require
its middle to lie on $e$, and two such middles allow us to include
both and clear the cut. This would force two more splits.

Write $e=AB$. Include $d,w,A,B$, choosing the split port and any
star edge. Exactly three incidences at $A,B$ are available to block
the cut. A demand guard cannot do so. It gets just one incidence per
port, so a first edge would let us include its demand, and a second
edge on a path would let us include the demand and the middle, leaving
at most two spare incidences at the middle. Thus the blocker is
monochromatic.

Say the star colors are $x,x,y$. The edge $dw$ has color $y$. At
$A,B$ the star has used two $x$ slots and one $y$ slot. To leave
three slots of one color, $e$ must have color $x$, and the blocker
uses all three remaining $y$ slots. In particular the two $x$ edges
of the star reach different ends of $e$.

**Set aside $g$.** No other demand path on this board meets any
star vertex. The two other boards see only one edge of the split
port each. Hence the enlargement argument applies to all paths of
the remaining guards. On the split board itself, the only demand
guard without three paths is $g$. It cannot block such a path cut,
since its split port misses the cut entirely. It also cannot block
any of the enlarged cuts in the argument. Indeed, $w,A,B$ have no
incidences of other demand guards, so none can be an outside middle
of another demand guard. The possible further enlargements in the
argument use background paths.

In the notation of [the enlargement argument](TRIANGLE_CHANNELS.md#2-a-demand-guard-cannot-block-another-demands-path),
the initial pair and each $q_i$ miss $w,A,B$. Thus none of the blockers
of the cuts through $q_i$ can be $g$. After a background path adds
a middle, either at most two incidences remain or the only possible
blocker is already the label blocking the cut through $q_3$. This
exhausts the uses of the path hypothesis there.

The exceptional guard $g$ can block **at most three** paths from
the remaining guards. Here we use a small local check. Normalize
$x,y$ to $0,1$. Reserve both slots of both colors at $d,w,A,B$.
The two other ports of $g$ have first colors $0,0$ or $0,1$ up to
order. Their four middle and tip positions avoid the reserved vertices.
List all identifications, discard loops and overuse, and apply the
opposite-color rule to these two paths. Neither can be blocked by
$X$. For each of the 15 surviving shapes, try all client pairs as
in §4, using the actual disjoint edges $dw,AB$ on the split port.
No four fit. This is `split()` in the checker.

## 4. The number of paths needing outside help

Keep all guards if no port splits, and otherwise all except $g$.
Write $N$ for their number. Every one of their $3N$ paths has a
blocker. Let $L_i$ count the clients received by retained guard $i$
from retained guards. Write $F$ for the number of paths blocked
outside this family. By §§2–3, $F\le3$. We will show

$$25F\ge7N.$$

Since $N\ge11$, this is impossible.

Here is the finite calculation. Use the [profiles and vertex records](TRIANGLE_CHANNELS.md#3-three-paths-in-each-direction)
of the previous argument, with two relaxations. List **all** feasible
multisets of incoming clients, including none. Also drop the restriction
on the opposite color in the guard's own shape, since $X$ could supply
a mixed blocker.

For clarity, number a receiving guard's target 2 and its first colors
$0,0,1$. Partition the six middle and tip positions and try all last
colors in $\{0,1\}$ up to exchange of the first two ports. Enforce
distinct ends and the two-use bound. A client blocked in color $x$
has target $1-x$, last color 2, first color 2 or $x$. Try every
ordered middle and tip in the guard's vertices such that each port
has an $x$-edge crossing the pair. Charge the three incidences at
the client's middle and tip. Reserve the guard's demand in colors
0 and 1. The client's demand can be ignored. We get 5,457 profiles.

For every guard assign integer weights to the following items.

* One record per vertex. It gives the roles supplied by the guard's
  paths and the roles requested by its clients. A role records middle
  or tip, target, first color and last color. As before, a demand
  reservation counts toward the load without supplying a path role.
* One outgoing item per path and one incoming item per client.
  An item gives the three colors of the path and, at its middle and
  tip, the color loads of the supplies and requests in this guard's
  records. Use separate weights for outgoing and incoming items.

Let $W_i$ be the sum at guard $i$. The certificate checks four
inequalities.

1. At every profile, $W_i\ge1000L_i-2720$.
2. The vertex records at any one vertex have sum at most zero.
3. Each outgoing item paired with its actual incoming item has sum
   at most zero.
4. An outgoing item on its own has weight at most zero.

For (2), total supplies must cover all requests, with surplus allowed
because some paths have outside blockers. Split a vertex's records
into groups as follows. Start with any one record. While a role is
missing, ask for a record supplying it. Once all requests are covered,
stop if the remaining records cover their own requests. Otherwise
some role in surplus is needed outside the group. Add a record
requesting that role and continue. The whole vertex has at most six
records, since each consumes a slot. The checker tries every eligible
next record, pruning only when the supplies together with the missing
roles already overfill a color. It tests 3,018 groups up to the
normalizations used for pricing.

For (3), compare the sender's and receiver's records at the middle,
then at the tip. At each, add the supplies and any roles still needed
to cover the combined requests. Discard a match only if a color
would be overfull. The remaining 1,617 pairs of item types include
every actual match.

Now sum in the two ways. By (2)–(4) the total is nonpositive. By (1)
it is at least

$$1000(3N-F)-2720N=280N-1000F.$$

This proves the inequality and the result. The coefficients were
found by linear programming. All checks above use integer arithmetic.

## 5. Counting stationary triangles

In the independent selector case suppose there are at most 93 retained
rows. The [earlier count](TRIANGLE_SATURATED.md#4-counting-all-three-colors)
gives four full nonterminal guards per target. A terminal guard with
five uses would force a fifth guard on **both** other boards, requiring
at least $14\cdot6+15=99$ rows. With all terminal guards full, a
sixth row of the wrong color forces at least $13\cdot6+18=96$ rows.

Thus 90 rows belong to the three terminal guards and twelve full
nonterminal guards. Any remaining selectors can all be silenced at
an unused port unless just one uses the last three rows on distinct
ports. After the [terminal deletions](TRIANGLE_SATURATED.md#2-moving-the-demands)
choose an inactive port of the third terminal guard. The extra
selector cannot guard a demand. Its three clean ports would replace
one demand by three and force at least six full guards on that board.
Nor can two demands share a guard, since deleting it would force at
least five. Hence the four demands have the four distinct available
guards per board, precisely the setting of §1. This is impossible.

We therefore need at least 94 rows. There are at least 16 selectors,
since each has at most six uses. With $v$ stationary triangles and
$p_i$ retained pairs of color $i$, we have $2p_i+1\le2v$ separately
for each color, counting its occurrence in the rainbow row. Thus
$94\le\sum_i p_i\le3v-3$ and $v\ge33$. This gives **49 triangles**.

The next possibility at 94 rows has a fourth use on the extra
selector, with multiplicities $2,1,1$. A port can now carry two
disjoint links. [Two single ports and a double](TRIANGLE_DOUBLE.md)
now excludes this case, giving 95 retained rows.

## 6. Reproduction and proof status

[The checker](../research/blockers/channel_slack.py) uses the standard
library and [three integer lists](../research/blockers/channel_prices.json)
indexed by the sorted normalized vertex, outgoing and incoming types.
The normalization takes the lexicographic minimum over color permutations
before extracting the loads. From the repository root run

    python3 research/blockers/channel_slack.py --lean > /tmp/slack.generated
    sed -n '/^-- BEGIN GENERATED$/,/^-- END GENERATED$/p' proofs/bk9-core/TripleSlack.lean |
      sed '1d;$d' | diff -u /tmp/slack.generated -
    cd proofs/bk9-core
    lake env lean -DwarningAsError=true TripleSlack.lean

[TripleSlack.lean](../proofs/bk9-core/TripleSlack.lean) checks the
numerical inequalities by kernel reduction. Each test is a sum of
at most sixteen terms, packed with a 4096 offset in 13-bit digits.
Zero terms and duplicate tests are omitted. The theorem `slack`
sums the same weighted items by guard and by group. The theorem
`impossible` uses the resulting bound. See also `one_split`,
`four_endpoints`, `shrink` and `order` for individual steps.

The proof from graphs to these hypotheses is written mathematics
and computation. In particular the cut reductions, completeness
of the profiles and matching tests, the 15 split shapes and the
assignment of certified sums to actual guards and groups are outside
Lean. The all-orders claim is recorded as argued plus computed.
