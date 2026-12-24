# Removing a selector with two links per port

Consider the [selector case](TRIANGLE_FREEDOM.md). There is one rainbow
row $r$. In each other row we have chosen an agreeing pair on stationary
triangles. The third entry is on a selector, a triangle used in no chosen
pair and disjoint from the terminals of $r$. Every port occurs at most
twice, including its occurrence in $r$. Different rows can use the same
selector.

**Result.** A trapped coloring in this class needs at least **46 triangles**
and **90 retained rows**. For each of the three two-color sets, at least
four selectors must each occur in six rows whose pair colors are exactly
that set. These twelve selectors are in addition to the three terminal
selectors. The restrictions on the colors hold at every order.

[The path argument](TRIANGLE_CHANNELS.md) now raises this bound to **48 triangles**.

Thus even arbitrarily many saturated selectors do no harm if one of
the three two-color sets occurs this way on fewer than four selectors.
The general question is open. The selector hypothesis is stronger than
requiring that some triangles have no fixed port.

## 1. A graph for one target color

Fix a color $z$. Keep as edges the pairs with color different from $z$.
Each edge retains the name of its selector and the port used there.
The graph has maximum degree four. Two ports at a stationary triangle
can contribute, each at most twice. The two terminals of $r$ whose
colors differ from $z$ have degree at most three.

Choose one port at each selector to receive $z$. This turns on all edges
of the chosen port, at most two per selector. If the two terminals can
be disconnected, put $z$ at the chosen ports and exchange the other
colors on the component of one terminal. This repairs $r$.

Call vertices *forced together* if every choice connects them. Equivalently,
they are on the same side of every **clear cut**, a cut for which each
selector has some port with no crossing edge. We need only consider the
case when the two terminals are forced together for every target.

A set $S$ of at least two vertices forced together, each of degree at
most three, will be called the demands. These need not be terminals
of the original problem. We will change both the graph and the demands.

**Observation.** At each demand, the three incident edges belong to
one selector, one at each port. Call it the guard. Indeed, its singleton
cut must fail to be clear. If there are at least three demands, no edge
joins two of them. Such an edge would have the same guard at both ends.
The cut around the two ends would be clear, since that port is already
used at both ends and neither end has any other edge on it.

## 2. Moving the demands

Suppose $v$ is a demand guarded by $g$. Call a port clean if it has
only one edge. For each clean port take the neighbor of $v$ on its edge.

**Deletion rule.** Delete all edges of $g$ and replace $v$ by the
neighbors obtained from the clean ports. We require at least one clean
port and all these neighbors outside $S$.

To prove the rule, take any clear cut after deletion. For any chosen
clean port, put $v$ on the side of the corresponding neighbor. This
lifts the cut to the old graph, since the only edges at $v$ belonged
to $g$. Hence that neighbor is on the side of every remaining demand.
Repeat for each clean port on the very same cut. The neighbors are
therefore all forced together. Each lost an edge and has degree at most
three. Two of them cannot coincide, since then the common neighbor would
have degree at most two, contradicting the observation.

There is a second way to delete a guard, **even when none of its ports
is clean**. If two demands share it and there is at least one further
demand, each port is exhausted by the two edges at those demands.
For any port put each demand on the side of its own neighbor. The same
proof works, with the remaining demand as the reference for all three
choices. Delete two demands and gain at least three distinct new ones,
already counting just the neighbors of the first.

The three terminal guards are distinct and each uses the
[five-row pattern](TRIANGLE_FREEDOM.md#what-can-block-a-single-terminal).
For a pair of terminals and a fixed target, two ports of each guard are
clean. The first deletion is legitimate even with just two demands, since
their guards are different. It gives at least three demands. Now delete
the second terminal guard. We have at least four demands. More generally,
if the two guards have $j$ and $i$ clean ports we get at least $j+i$.
The deletions are implications about cuts. No row is discarded in the
actual coloring problem.

## 3. What survives every deletion

Among subsets of the remaining selectors that still admit at least this
many demands, take one of minimum size. A shared guard could be deleted.
A guard with even one clean port could also be deleted. Hence the demands
have distinct guards and **each port of each guard has two edges**.

There is more. Write the two edges on any port of such a guard $g$ as
$vw$ and $e$, with $v$ the demand. For some choice of the other selectors,
$e$ alone must cross a cut separating demands when we choose this port
of $g$.

Indeed, delete $g$ and try replacing $v$ by $w$. The number of demands
would be unchanged and $w$ has degree at most three. By minimality some
clear cut separates this proposed set. Return $v$ to the side of $w$.
The old demands are now separated, $vw$ is internal and the other
selectors can all avoid the cut. Thus $e$ must cross. For this choice
it is a bridge between demands. This assertion is in the reduced graph.
The witnessing choices can differ from port to port.

## 4. Counting all three colors

For a selector, record the set of colors of the agreeing pairs in all
its retained rows. A surviving guard uses all six slots on active edges,
so its set omits $z$. At its demand three incident edges cannot all read
one color, since a port at the demand has just two uses. Its color set is
therefore **exactly the other two colors**.

This proves that the four guards for each target are distinct from the
four for either other target. Each terminal guard has all three colors
in its five-row pattern. Thus there are at least twelve selectors used
six times each and three others used at least five times each.

If the latter three are all full we have at least 90 retained rows.
Otherwise a terminal guard with only five uses has three clean ports
for a target different from its terminal color. For that target we get
at least five surviving guards. This gives at least $13\cdot6+3\cdot5=93$
retained rows. In either case at least 15 selectors and
$\lceil(2\cdot90+3)/6\rceil=31$ stationary triangles are required.

## 5. The two edges at the boundary

Here is a further argument for the boundary case. Suppose there are
exactly 46 triangles. The counts force 15 selectors, 31 stationary
triangles and 90 retained rows. All selectors are saturated. At a
terminal reading $x$ the sixth row of its guard must have pair color
$x$. Otherwise take that sixth color as target. The port with the
single $x$ in the five-row pattern would be clean as well, giving a
fifth surviving guard for that target.

**Claim.** On every port of each of the twelve nonterminal selectors,
the two edges form a path of length two.

Fix a target and delete the two terminal guards as in §2. There are
four demands. The third terminal guard has a port with no active edge,
so we may always choose it and ignore this guard. Of the remaining
selectors only the four with the other two colors can guard a demand.
All others have at most one active pair color, which cannot supply
three incidences at a vertex. The four demands have distinct guards,
since a shared guard could be deleted and §3 would require at least
five. Thus every selector capable of guarding a demand already guards
one. These are the only properties of the boundary used below.

For a demand $v$ guarded by $g$, write the edges of one port as $vw$
and $e$. Call the port *split* if $e$ misses $w$. It already misses
$v$ by the observation in §1.

1. **A split port needs another guard.** Take the cut around $v,w$,
   choosing the split port at $g$. Neither of its edges crosses. The
   other selectors have to block this cut at $w$. Only three incidences
   remain there, so all three belong to one other guard $h$, one per
   port. Write $y$ for its demand. None of those three edges can run
   to $y$. If one did, choose its port at $h$. The cut around $v,w,y$
   would be clear. The chosen edges at $g,h$ meet the set only on
   the two internal edges, and no other selector meets it. Hence the
   three **second** edges of $h$ all meet $w$.

2. **A guard can serve at most one split port this way.** Suppose two
   split ports use $h$ at $w,w'$. These vertices are distinct, since
   each has only one incidence outside $h$. Every second edge of $h$
   must then join $w$ to $w'$. Take the cut around $w,w'$ and their
   originating demands. Choose the indicated split ports, or just one
   of them if they belong to the same guard. No second edge of those
   chosen ports can meet either $w$ or $w'$, whose four incidences are
   accounted for. Any choice at $h$ now works. This separates at most
   two demands from the others, a contradiction.

3. **The guard $h$ must itself have at least two split ports.** If a
   port of $h$ is not split, its two edges form $yq,qw$. Choose this
   port and the original split port at $g$. If $e$ misses $q$, the cut
   around $v,w,q,y$ can be cleared. Only $q$ can see other selectors,
   on at most two incidences. Thus $e$ meets $q$. If two ports of $h$
   were not split, their middle vertices $q,q'$ would be different,
   since a common middle would need four incidences at $h$ as well
   as $e$. So $e=qq'$. Take the cut around $v,w,y,q,q'$. At $g$ choose
   the original split port and at $h$ either of the two paths. At
   most one other incidence remains at each of $q,q'$. Again no other
   selector can block the cut.

In the last step neither middle vertex is a demand, since it is
adjacent to the demand $y$. If there are $s$ split ports, the first two
steps give $s$ distinct guards. The third gives at least $2s$ split
ports on those guards. Thus $s=0$. This proves the claim. The same
argument works at any order in a reduced graph satisfying the properties
at the start of the proof.

This gives a concrete case at order 46. For each target there
are four demands, each with three choices of a two-edge path. The
remaining selectors with only one active pair color can still connect
different paths. The [three-board argument](TRIANGLE_CHANNELS.md) shows
that some choice disconnects the demands on at least one board.

## 6. Verification

* [TripleSaturated.lean](../proofs/bk9-core/TripleSaturated.lean)
  proves the graph argument. See `outside`, `lift`, `reduce`,
  `essential`, `saturated` and `many_guards`. The cut for the second
  edge is formalized. Interpreting it as a bridge uses connectivity.
* [TriplePalette.lean](../proofs/bk9-core/TriplePalette.lean) proves
  the disjointness of the three families and the bounds of 90 rows
  and 46 triangles from the three boards and the incidence data in
  `Scene`. This includes the distinct terminal guards, their color
  and clean-port counts, and the relation of full slots to pair colors.
* [TripleSteer.lean](../proofs/bk9-core/TripleSteer.lean) gives the
  exchanges for a clear cut and the two-cover calculation. Building
  the three boards and their `Scene` data from the triangle system
  is a paper argument, using the earlier [terminal analysis](TRIANGLE_FREEDOM.md).
  Section 5 here is also a paper argument.

From the repository root, using the project's Lean and Mathlib versions,

    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleKempe TripleSteer TripleSaturated TriplePalette; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
