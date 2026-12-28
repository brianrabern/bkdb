# Counting repeated contacts on high triangles

There are two ways a low edge can cause trouble. Its ends may see
the same three highs, in which case we need two of those highs to
agree in color. Or they may see six different highs, in which case
keeping the same palette on all high triangles can be a mistake.

Let $G$ be a finite simple $K_5$-free graph of maximum degree at most
five. Its degree-five vertices, the *highs*, induce disjoint triangles.
The other vertices are *low*. A *piece* is a component of the graph
induced by the lows. A triangle's three vertices are its *ports*.
A contact is an edge from a port to a low. Each port has three
contacts, so a high triangle has nine.

## A four-color theorem

**Theorem 1.** If every piece is an edge meeting at most two high
triangles, $G$ is four-colorable.

There is no connectivity assumption. Both ends may meet the same
triangle, even at all three ports. Different edges can use different
patterns. [Lean](../proofs/bk9-core/TriEdgeColor.lean) proves the
slightly stronger statement that we need the hypothesis only on
pieces that can fail to extend some proper four-coloring of the
highs. The proof has no external density input.

**Why use a fourth color on the highs?** Take triangles $A,B$ with
ports numbered from 0 to 2. For each $i$ add a low edge whose ends
respectively see

$$
(A-\{A_i\})\cup\{B_0\},\qquad \{A_i\}\cup (B-\{B_0\}).
$$

This graph is 3-connected. No low sees all of either triangle.
If the triangles use the same palette, some $A_i$ has the color of
$B_0$. Each end of the corresponding edge then has only the missing
color left. Different palettes work, since the two neighborhoods
together see all four colors. The [example check](../research/blockers/mixed_masks.py)
tests all 576 assignments and all cuts of size at most two.

### The averaging step

Color the highs first. A low edge $xy$ can fail only when each end
sees three different colors and the two sets of colors are identical.
Otherwise the ends can choose different available colors. Thus each
edge we need to consider has exactly six contacts.

Take any nonempty family of these edges. Give each high triangle
one entry for each edge of the family meeting it. The average number
of contacts per entry is at least three, since each edge contributes
six contacts and at most two entries. So some triangle $Q$ with $d>0$
entries has at least $3d$ contacts in the family. Consequently $d\le3$,
and when $d=3$ each port uses all three contacts.

Remove these $d$ low edges from the family, solve the rest
inductively, and vary only the coloring of $Q$. The following local
lemma finishes the proof. [Averaging and local step in Lean](../proofs/bk9-core/TriEdgeTurn.lean)

### The local lemma

Of the 24 injections from $Q$ to the four colors, at least one
works for the $d$ edges, with everything else fixed.

Here is a counting proof. For each edge look at the two subsets of
$Q$ seen from its ends. A *double* is an edge with identical subsets.
The subset is nonempty and has size at most two by $K_5$-freeness.
Different doubles use disjoint sets of ports, since each uses a port
twice.

* A double on one port can be satisfied by giving that port either of
  two specified colors. A double on two ports can be satisfied by
  including one specified color on the pair. Indeed, match a color
  seen outside $Q$ at one end. If the outside colors already repeat,
  the edge is free. Each double therefore rejects at most 12 injections.
* Every other edge rejects at most six. Remove the common ports from
  the two subsets. In a failure, the colors on the remaining ports at
  each end are prescribed as an unordered set. They must be precisely
  the colors seen outside $Q$ at the opposite end but not at this end.
  This follows from equality of the two color sets, injectivity on
  $Q$, and distinctness at each low. A prescribed singleton or triple
  leaves six injections, a prescribed pair leaves four. Two nonempty
  disjoint prescribed sets leave at most two. Thus an edge rejecting
  six has **one or three** ports occurring just once.

With at most two edges the bounds suffice unless both are doubles.
Two disjoint singleton requests can choose different colors. For a
singleton and a pair choose the singleton's color different from
the color requested on the pair.

Now suppose $d=3$. Every port occurs three times. Three doubles
are impossible by parity. With no doubles the sum is at most 18.
With one double the only possible cover would have sizes $12,6,6$.
But then the two nondoubles each have an odd number of single
occurrences, whereas the total number of contacts is odd and the
double contributes an even number.

With two doubles every port belongs to one of them, since the last
edge can meet a port at most twice. So we have a singleton and a
pair. The third edge uses each port once. Pick the singleton's color
different from the requested color on the pair. There are four ways
to fill the pair with its requested color and another color. If the
last edge splits its three contacts between its ends, it rejects at
most two injections. If it sees all three at one end, it forbids at
most one missing color. Both possible missing colors occur among
the four choices. This proves the lemma. $\square$

Lean uses a finite check of this local lemma. The table in
[TriMasks](../proofs/bk9-core/TriMasks.lean) indexes contact counts
by three base-eight digits, one per port. One bit per injection
records a rejection. For each of the 25 nontrivial patterns, Lean
checks that every pair of outside color sets is covered by a listed
mask. It then checks that two masks under the port bounds or three
masks filling the ports never cover all 24 bits. The excluded patterns
are no contact and both ends seeing all three ports. The latter gives
a five-clique. The table is checked by kernel reduction and does not
depend on the Python generator.

[Extracting an injection](../proofs/bk9-core/TriMaskRoom.lean) ·
[Encoding the coloring](../proofs/bk9-core/TriEncode.lean) ·
[The low edge](../proofs/bk9-core/TriEdgeRow.lean)

## A mixed three-color theorem

Return to the [three-color approach](TRIANGLE_RINGS.md). We keep a
fourth color in reserve for the lows. A piece is *tiled* if it
partitions into connected induced subgraphs of order at least two
that stay connected after deleting any one vertex. An edge counts.
A [blocked piece](SIGNED_CONTACTS.md) is tiled and all its vertices
have degree four.

**Theorem 2.** Suppose $G$ is 3-connected. For each tiled piece $U$
one of the following two conditions suffices. The conditions can be
different for different pieces.

1. Choose a nonempty set of leaves of $U$ with three high neighbors
   each. At each triangle they meet, the maximum number of neighbors
   there of any chosen leaf is one or two, and at least two chosen
   leaves attain that maximum.
2. Each vertex of $U$ has at most one neighbor per high triangle,
   and $U$ meets at most two high triangles. It has at least 11
   contacts in all, or at least seven if $U$ stays connected on
   deleting any one vertex.

Then $G$ is four-colorable. In the first condition the simplest choice
is two leaves meeting the same triangles with the same multiplicities.
We allow both $1+1+1$ and $2+1$. They need not meet the same ports.
There is no bound on the number of triangles met by other vertices
of that piece. If only condition 1 is used, 3-connectivity and
$K_5$-freeness are unnecessary.

[Lean statement](../proofs/bk9-core/TriEdgeColor.lean) ·
[Leaf-only version](../proofs/bk9-core/TriMatched.lean).
The formalization uses the four-critical density bound of
[Kostochka and Yancey, Theorem 4](https://arxiv.org/pdf/1209.1173#page=3)
as the explicit hypothesis **DensityFour**. As in the
[earlier result](TRIANGLE_RINGS.md#proof-of-theorem-2), a
vertex-minimal obstruction has a spanning critical subgraph.

### A budget of fifteen

Each piece makes one request. At a triangle $Q$ fix all other colors.
Write $r$ for the number of permutations of the three colors on $Q$
that fail the request, taking $r=0$ when the request ignores $Q$.
Write $m$ for the number of contacts of $U$ with $Q$, and $d$ for
the number of ports with at least two contacts in $U$.

Across disjoint pieces the sum of $m+2d$ is at most **15**. Indeed
the nine contacts can be used only once, and no two pieces can each
use the same port twice. Ask each piece to satisfy

$$
2r\le m+2d.
$$

Whenever a request using $Q$ saves four units, so $2r+4\le m+2d$
for every fixing of the other triangles, we can remove all requests
using $Q$. Solve the rest and return to $Q$. The removed requests
reject at most $\lfloor(15-4)/2\rfloor=5$ permutations altogether.
One of the six works. This induction needs no restrictions on cycles.
[General lemma](../proofs/bk9-core/TriCredit.lean)

### The leaf requests

Ask that some chosen leaf see two equal colors. This gives a surplus
on its list, so we can color the piece greedily toward the leaf.

Take a triangle used by the request and two chosen leaves attaining
the maximum $k$ there. In a failure each leaf sees all three colors.
When $k=1$ this fixes the color at the port seen by the leaf. When
$k=2$ it fixes the color at the omitted port. Thus $r\le2$. Moreover,
if two different permutations fail, the two leaves must specify
the same port, since fixing two positions would determine the
permutation. Consequently they use exactly the same $k$ ports.
This gives $m\ge2k$ and $d\ge k$ when $r=2$.

For $k=1$ we can pay $2r$ even if $r\le1$, since $m\ge2$.
For $k=2$ we always save four. If $r=2$ the credit is at least
eight. If $r\le1$, four contacts already force a doubled port,
giving at least six. [Pinning a port](../proofs/bk9-core/TriPins.lean)

### The other requests

Ask for the piece itself to extend. Consider only pieces that can
block some coloring. As in [the two-triangle argument](TRIANGLE_RINGS.md#proof-of-theorem-1),
a single high triangle cannot suffice. Each of the two high triangles
has at least two contacts in the piece. Otherwise choose an end
missing that triangle off its attachment, or, in a single block,
name the only contact vertex as the attachment. The other vertices
of that end must see the same single high, by tightness and equal
lists. That high and the attachment give a separating pair.

When $r\ge2$, each end uses just one port in each triangle off its
attachment. Either one end uses both ports at every noncut vertex,
giving a doubled port, or both ends force equalities of port colors.
Two permutations satisfying both equalities force the same pair of
ports at both ends. Again $d\ge1$. When $r\ge3$, both ends use both
ports throughout. They must use different ports of $Q$, so $d\ge2$.
The earlier proof gives $r\le3$. These bounds pay $2r$ in all cases.

With at least 11 contacts one triangle has at least six. This saves
four, since $r=2$ needs one doubled port and $r=3$ needs two. In
a single block $r\le1$ by the same separating-pair argument. With
at least seven contacts one triangle has at least four, again
saving four. [Lean proof](../proofs/bk9-core/TriSpan.lean)

### What is left after removal?

Only leaf requests with $k=1$ throughout remain. Choose one of the
designated leaves from each. Every triangle used by a representative
spends at least two contacts on its piece, so at most four chosen
leaves meet any triangle. The [four-leaf density argument](TRIANGLE_RINGS.md#proof-of-theorem-2)
gives a three-coloring of the highs and these representatives.
Forgetting the representative colors satisfies every remaining
request. The [subfamily lemma](../proofs/bk9-core/TriPairs.lean)
keeps the representatives inside the original choices. Now undo
the removals. $\square$

## Where the two arguments stop

Theorem 1 cannot simply be run on the edges left after Theorem 2.
Changing palettes on a high triangle may spoil an earlier leaf
request or make an untiled piece relevant again.

There is a sharp obstruction to a purely local four-color step.
Give $Q$ three low edges, one per port. At both ends of edge $i$ put
that port and two other high neighbors with frozen colors 0 and 1.
The port must have color 0 or 1, which cannot work at all three
ports. Here each edge uses **two** contacts at $Q$. The
[24-vertex example](../research/blockers/mixed_masks.py) realizes
this in a 3-connected graph with single contact and with every
degree correct. Changing the coloring of one other triangle repairs
it. Both examples in this note are four-colorable.

The full triangle case of Conjecture 12.1 remains open. Even with
only low edges, the average used in Theorem 1 can drop below three
when they meet more than two triangles. The example shows why one
may have to reopen a neighboring triangle.

## Verification

From `proofs/bk9-core` with Mathlib and the replay tools installed,
run `lake env bash verify-mixed.sh --replay`. The
[script](../proofs/bk9-core/verify-mixed.sh) audits 39 declarations,
including the local tables, the graph theorems, and the earlier
leaf theorem after factoring out the subfamily lemma. Theorem 1
has no density hypothesis. Theorem 2 has the explicit input above.
The examples and the reconstruction of all 166 maximal masks run
with `python3 -B research/blockers/mixed_masks.py` from the repository root.
