# Two monochromatic selectors

In the [three-board problem](TRIANGLE_GROWTH.md#4-three-colors), allow
any number $e$ of extra selectors with six edges each. Suppose **each
extra is monochromatic**. There are $N$ ordinary guards in all, at
least four per target. If all three boards are trapped, then

$$2N\le 11e.$$

In particular **two monochromatic extras cannot suffice**, at any
finite order. The proof uses a cut argument and a local computation
on at most six edges of one selector at a time.

This leaves one palette pattern for two extras. Up to renaming colors
it is $\{0\},\{1,2\}$. In particular this is necessary at the
[52-triangle boundary](TRIANGLE_GROWTH.md#5-counting-the-selectors).
The mixed selector is a two-color background label on board 0, where
the argument below needs a one-color blocker.
[The mixed selector on board zero](TRIANGLE_MIXED.md) takes up
this last case and excludes it at every order.

## 1. Counting a second client

Fix a target and erase its color. Every background label on this
board is monochromatic, including the projections of ordinary guards.
It has at most two incidences at each vertex. In particular it cannot
block the cut at the first end of a split port. Thus the
[split argument](TRIANGLE_GROWTH.md#3-disjoint-edges) applies directly
without suppression. Every guard port on its own board is a path.

Put a demand and one of its paths inside. There are at most five
incidences left for other labels. By §2 the unique blocker is a
background label. Call the path a *client* of this label. If the last
edge of the path has color $b$, the blocker uses the other active
color $x$, since only two $b$ slots remain across the middle and tip.
It has to meet both vertices.

Here are the two local facts we need.

* An ordinary guard receives at most one client per other board. If
  it receives two in all, two of its own paths have colors $x,b$ in
  that order, with distinct middles and a common tip (§3).
* The two paths in such a pair are clients of the **same extra**.
  Indeed, their middles have only one $x$ slot left each. Both $x$
  slots at the common tip must belong to each blocker, so the blockers
  coincide. An ordinary label cannot take both clients on this board.

Charge each path blocked by an extra to that extra. Also charge one
unit for each guard receiving two clients, to the extra blocking
the indicated pair. These pairs use distinct paths. If $D$ guards
receive two clients, ordinary guards receive at most $N+D$ of the
$3N$ paths. The extras therefore receive at least $2N-D+D=2N$
units. Section 4 bounds the charge to each extra by eleven.

## 2. Five incidences suffice

Consider any cut with one or two demands inside and at least two
outside. Some labels have already been given a port wholly inside,
including the guards of all inside demands. Suppose at most five
incidences inside remain for all other labels. We claim that **a
demand guard cannot block**. This extends the
[enlargement argument](TRIANGLE_DOUBLE.md#1-enlarging-a-cut) to
background ports with arbitrary pairs of disjoint edges.

Suppose a guard $h$ blocks. If both non-demand vertices of a path
are inside, include its demand and choose that path. At most two
incidences remain. Thus every path has precisely one of these vertices
inside. Let $q_1,\ldots,q_n$ be the outside middles. The paths use
$6-n$ incidences, leaving at most $n-1$ old incidences for other
labels. For each $i$ add the demand of $h$ and $q_i$. Some label
must block, using at most two incidences at $q_i$ and at least one
old incidence. Repeated middles are impossible since they have no
spare incidence. Thus $n=2$ or $3$.

If a label blocks all three enlargements, a port missing the old
set must meet all three middles. It belongs to a background label,
since a demand path has only two non-demand vertices. One edge joins
two middles. If the other edge meets either of these, the port is
a path through all three and we include all three. Otherwise include
just the joined pair. Choose the path of $h$ through any included
middle. At most two incidences remain on the added vertices, and
none on the old set if the blocker used both old incidences. If it
used only one, it takes both spare incidences at every middle.

Otherwise a label $k$ using only one old incidence blocks two
enlargements, say 1 and 2. Both ports missing the old set must meet
both middles. They take the two spare incidences at each. Neither
can be a demand path, which would use three incidences across the
two vertices. A port joining $q_1,q_2$ directly works by including
both. There are two other possibilities.

* If both ports are paths $q_1u q_2,q_1v q_2$, try including both
  middles with $u$, then with $v$.
* If a port is disjoint, say $q_1u,q_2v$, try including $q_1,u$
  alone, then $q_2,v$ alone. In each trial the other edge stays outside.

In each trial use the path of $h$ through the indicated middle.
The only new room is at $u$ or $v$. A label blocking there alone
would have three incidences at that vertex, one per port, hence
three demand paths with that common tip. We justify the exclusion
of this case below. Thus $n=3$, and the blocker $l$ for $q_3$ must
also block both trials because it owns the last old incidence.
The vertices $q_3,u,v$ are distinct. A repeated path middle has
no room, and $q_3$ already uses all four incidences at $h,l$.
Each of the two ports of $l$ missing the old set meets all three
vertices. In the path trials each vertex has room for just two
incidences. In the disjoint trials $u,v$ could have three. However
$l$ must be a background label since each missing port meets three
vertices, and hence has at most two incidences per vertex.

One missing port therefore joins two of the three vertices and its
other edge misses that pair. Combine the two corresponding trials
(including the trial through $q_3$ if indicated). The chosen port
of $k$ still avoids the cut. In the disjoint case we add either both
ends of an edge or neither. At most two incidences remain, a contradiction.

**The common-tip detail.** First prove the assertion starting with
just one demand inside. If a new blocker uses three tips at $u$
alone, add its demand and try each of its middles. There is still
a demand outside. The only edge we must keep outside is $q_2v$ in
the disjoint trial through $u$. At most one of the three middles can
meet this edge, since $q_2$ is full and $v$ has at most three free
incidences. Thus we have at least two trials. Each middle needs
both spare incidences and the last old incidence to block. They
must be distinct. The same $l$ now has its two missing ports meeting
$q_3$ and those two middles. As above, include the joined pair,
keeping $q_1,u$ inside and the unused edge outside. This proves
the one-demand assertion. It follows that **every** demand path
has a monochromatic blocker on its initial cut. Three paths of a
guard cannot share a tip, since the one remaining incidence there
would have to be opposite in color to all three last edges. This
proves the assertion also when we start with two demands.

## 3. Testing an ordinary guard

Use the [ordinary shapes and client lists](TRIANGLE_CHANNELS.md#3-three-paths-in-each-direction).
Normalize the guard to target 2 and first colors $0,0,1$. Enumerate
the last colors and identifications of middles and tips respecting
the two-use bound. On each path the guard itself can occupy at most
one slot of the color opposite its last edge across its middle and tip.

A client of its color-$x$ projection has last color 2. Both non-demand
vertices are endpoints of projected edges and the pair cuts each
projected port. Try both first colors. Reserve both slots of colors
0 and 1 at the guard's own demand, where other labels cannot use
either color. For clients on different boards only one shape fits,
with demand $d$ and paths

$$d m t,\quad d m' t,\quad d r s,$$

all five named non-demand vertices distinct. The color sequences
are $(0,1),(0,1),(1,0)$. This gives the pair in §1.

For clients on the same board take one or both paths and their demands,
and include all vertices of any one projected port. If two paths have
the same demand we may choose either. Keep tests leaving at most
five incidences for further labels after subtracting the projection
and the three incidences of each included path. Section 2 requires
a monochromatic blocker. Count free slots separately by color after
charging the projection and **both** clients wherever present. An
unchosen client belongs to a demand guard, so it cannot help.

Of 241 feasible pairs, 233 give a test with fewer than three free
slots of either color. The other eight give two tight tests in the
same color, sharing two of their three slots. Their union has no
room in the other color. Use the [overlap argument](TRIANGLE_DOUBLE.md#2-one-client-per-board).
The common contacts force the same label and the private contacts
force the same third port. If this port joins the private vertices
by an edge or a path, include the union and any intervening middle.

Here too disjoint edges are possible. Starting with each test
separately, include the far end on its private edge, leaving the other
edge outside. No monochromatic label can block at the new vertex
alone. A demand guard cannot use three tips there by §2. So each
trial needs the other client's guard to block, using that client on
the old set and at least two incidences at the new vertex. Now take
the union, both demands and both far ends. At most two incidences
remain. This rules out the last eight pairs.

## 4. Testing an extra

Name its color 0 and the other active color 1. A client has last
color 1. Enumerate its ordered middle and tip among the endpoints
of the six edges, requiring that its pair cuts all three ports.
A client cannot repeat since its middle needs two incidences and
the extra needs at least one there.

Try sets of clients respecting both color capacities. For one or
two chosen clients, close their vertices under one port of the extra,
adding the other end of any edge meeting the set. If the whole port
is inside, use the five-incidence test of §3. Otherwise one edge
remains outside. When neither color has three spare slots only a
demand guard can block. Use the following necessary conditions.

1. At least four incidences must remain, counting unchosen guards.
   With just three the blocker uses one per port, all tips.
   Choose a middle avoiding the outside edge and include its demand.
   Such a middle exists since the two endpoints have room for at
   most one middle each. At most two incidences remain.
2. The blocker must touch on three different paths. Ignore the
   middle of any chosen path of colors $(1,1)$. Its only possible
   spare incidence has color 0. It cannot be another path's middle
   and cannot be a tip, since that would need a color-1 blocker
   there. On the remaining vertices count every unchosen client
   meeting the set once, then add all unused slots. The sum must
   be at least three.

For the extra unit in §1, consider two $(0,1)$ clients with common
tip from one guard. Each middle has just one edge of the extra.
If its far end has degree two in the extra, it must miss every
client on this board. Indeed include the path and that far end.
The common tip is full, the middle has at most one spare slot of
color 1, and the far end at most two of color 1. A client there
would leave fewer than three for any monochromatic blocker, and
condition 1 excludes a demand guard. The second edge of the port
may stay outside, since the common tip has its two contacts on the
other two ports. Count a bonus for every pair passing this test,
even without checking that they come from the same guard.

Finally combine two profiles of the **same** six edges. The sets
of middles of $(0,1)$ clients must be disjoint between the boards.
Each such middle spends the last color-0 incidence there on its
first edge. The two demand guards belong to different targets.

The extra has maximum degree two, so it is a union of paths and
cycles, allowing a two-edge cycle. Enumerate six loopless edges
with two per port. Sort edges within ports and ports by their edge
lists, introducing vertices in order of first appearance. This
includes the lexicographically least numbering of every layout.
Identify components by words of port names up to reversal and,
for cycles, rotation. Allow a common permutation of the port names.
There are 126 layouts and 37,530 one-board profiles including empty
ones. The maximum combined charges have distribution

| Charge | 0 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|
| Layouts | 10 | 20 | 19 | 8 | 26 | 9 | 22 | 4 | 7 | 1 |

## 5. One monochromatic extra and one mixed extra

Let the palettes be $\{0\}$ and $\{1,2\}$. Write $a$ for the number
of ordinary guards on board 0 and $n$ for the total on boards 1 and 2.
Write $f$ for the number of clients of the monochromatic extra on those
two boards. Then

$$2(n-a-1)\le f\le 10,\qquad n\le a+6.$$

Indeed, all background labels on boards 1 and 2 are still monochromatic.
Their demand guards still give paths. Section 4 without bonuses gives
at most six clients on either board and ten in all. Each of the $n$
guards can receive at most one client on the other board by §3.

The $a$ remaining guards and the mixed extra each project to two
monochromatic labels with six edges between them. We make no path
assumption on board 0. Run the tests of §4 on arbitrary loopless
projections with three, four or five edges and no empty port, using
the tight-pair overlap test of §3 for three singletons. These give
respective upper bounds of one, two and two clients. For the overlap
test with three singletons the proof of §3 uses only the two clients
and the two tight cuts. No demand at the projected label is required.
Fewer than three edges give no client. Thus **at most two** clients
can be received on the two boards together, whether the edge counts
are $3+3$, $4+2$ or $5+1$.

Counting gives $3n\le n+2(a+1)+f$. In particular with four demands
per board the monochromatic extra must block **at least six** paths.

To apply this at 52 triangles, use the demands just after terminal
deletion. An increase above four on any board would force at least
13 full guards plus two full background selectors outside the guard
families, by [the growth bound](TRIANGLE_GROWTH.md#5-counting-the-selectors).
A shared guard would give just such an increase. Of the fourteen
remaining selectors, the twelve reduced guards and two extras, only
the four guards omitting $i$ can guard a demand on board $i=1,2$.
Indeed the other guards lose a first color, and neither extra has
both active colors there. Thus the two good boards have the four
required guards even before minimization. On board 0 the mixed extra
could itself be a guard. The count on the good boards needs only the
five two-color projections. If both extras were monochromatic, all
three boards would have the required guards, already excluded by §1.

**At 52 triangles, $7\le f\le10$.** Each color occurs on 34 retained
pairs. Each terminal guard has two pairs of each color, since a sixth
row of the wrong color gives a fifth demand on some board by the
[clean-port count](TRIANGLE_SLACK.md#5-counting-stationary-triangles).
The monochromatic extra uses six rows of color 0. This leaves
$34-6-6=22$ such rows for the eight guards on boards 1 and 2.
Each uses at least one, and a guard receiving a client on the other
board uses at least three, one per port. Thus at most seven of the
eight can receive a client there. The other five projections together
receive at most ten. This leaves at least $24-7-10=7$ for the
monochromatic extra.

## 6. Verification

[Python checker](../research/blockers/channel_mono.py) and
[Lean verification](../proofs/bk9-core/TripleMono.lean).
Run from the repository root.

    python3 research/blockers/channel_mono.py --lean > /tmp/mono.generated
    sed -n '/^-- BEGIN GENERATED$/,/^-- END GENERATED$/p' proofs/bk9-core/TripleMono.lean |
      sed '1d;$d' | diff -u /tmp/mono.generated -
    cd proofs/bk9-core
    lake env lean -DwarningAsError=true TripleMono.lean

Lean checks the ordinary free-slot masks, the compatibility of all
supplied high-scoring profiles and both counting inequalities. A profile
scores at most seven in the enumeration. Profiles of score at most
four therefore need no pair test. The graph arguments, completeness
of the generator, the short projection and one-board bounds and the correspondence of
the input with the boards are external. The result is argued plus computed.
