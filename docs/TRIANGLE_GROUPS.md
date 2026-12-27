# Turning connected groups of agreeing ends

Use the [stationary row problem](TRIANGLE_BOUNDARY.md). There is one
rainbow row $r$. Each port is used at most twice, including in $r$.
Each other row is entirely stationary or has one independent selector
and two agreeing stationary entries. All terminals of $r$ are stationary.

Suppose exactly three stationary rows are mixed. Draw one edge for
each, between its two agreeing ends. Let $t$ count the terminals
incident to these edges. Ignore isolated vertices when asking if
the three edges form a connected graph. Parallel edges are allowed.

**Results, at every finite order.**

* If $t=1$, repair is possible. The last step turns the two ends
  of a parallel pair together with a root.
* If $t=3$ and the three edges form a connected graph, repair is
  possible. This includes chains, stars, cycles and repeated edges.
* If $t=2$, a largest owner tree in a trap has **at most four
  owners**, counting the root. This is a bound on the tree only.

The [earlier bound](TRIANGLE_BOUNDARY.md) excludes $t=0$.
[Three mixed rows marking two terminals](TRIANGLE_OWNERS.md)
now excludes $t=2$. The disconnected case with $t=3$ remains
open, as does Conjecture 12.1. The number of monochromatic stationary rows is
unrestricted throughout.

## 1. Which vertices can turn together?

Call the singleton color of a stationary row $c,c,b$ its ban.
Fix a color $z$. Join the agreeing ends of every stationary row
banning $z$. We can turn any union of the resulting components
provided that **every selector has a port clear of active crossing
edges**. Here a selector row is an edge between its agreeing ends,
active if their color differs from $z$. Put $z$ on a clear port
of each selector, then turn the chosen group fixing $z$.

Indeed, when a row contains exactly one $z$, the two other entries
have to move together. All other rows are automatically safe.
This applies even when the singleton of a stationary row moves.
If the group separates the two terminals not reading $z$, we are
done. See [the return argument](TRIANGLE_RETURN.md#2-returning-to-the-root)
for the interpretation as component exchanges. We use the same
test at successive stages, checking the intermediate rows as well.

## 2. Three marked terminals

Name each terminal by its color in $r$. By the
[terminal assignment](TRIANGLE_BOUNDARY.md#1-count-internal-edges-not-all-the-owners),
each terminal $i$ sends an edge $M_i$ to its agreeing partner.
Its pair and ban colors are the two colors other than $i$. The
assignment uses all three rows. No edge can be a loop.

A **leaf** receives no edge. Its contacts in a trap are particularly
simple. For a leaf 2 with pair 0 and ban 1 the selector edges must
look as follows, with one selector $H_2$.

| Common port | Other port | Other port |
|---|---|---|
| 2, 0 | 1 | 1 |

Here and below the entries are the original agreeing colors.
Indeed, trying to turn just 2 fixing 0 forces $2,1,1$ across all
three ports of one selector. Otherwise the clear-port choice works.
The only spare place at the leaf is a 0.

**Why that last 0 is forced.** Turn the leaf fixing 2, then fixing
1, turning its guard with it on the second step. Start the guard
with 2 on the 2 port and 1 and 0 on the other ports. The original
1 edges see the leaf change from 1 to 0 to 2. Their selector
colors go from 1 to 1 or from 0 to 2 at the second step. The
original 2 edge sees 2 and then 0 on both leaf and guard. The
stationary pair becomes $1,0$ with singleton 1 and stays good.
A spare 0 on either other port simply takes selector color 1.
On another label we can also give it 1. A stationary occurrence
there would be monochromatic or a singleton, either harmless.
Thus only a 0 on the 2 port can prevent repair. In particular
the leaf has no further stationary occurrence.

### An edge entering a terminal

Suppose leaf 1 points at 0 and 0 receives only that edge.
Then $M_0$ has pair 2 and ban 1. Otherwise fixing 1 at 0 changes
its defect entry, is permitted by both rows, and the incoming pair
uses an active place. There are at most two active selector edges.

If $M_1$ also has pair 2, turn 0 and 1 together fixing 0. At 0
the singleton test fixing 2 has forced $0,1,1$ on distinct ports
of one guard. Its two 1 edges are active. At leaf 1 the active
edges are confined to its common port, carrying 1 and 2. To
block the turn the guards must coincide and that common port
must be the port of the 0 edge. This would put three rows on it.

Otherwise $M_1$ has pair 0 and ban 2. At 0 the remaining three
places must carry $1,1,2$ on distinct ports of a guard. To see
this, try turning 0 fixing 0 and then fixing 1, taking any
selector with an active contact along on the second step.
If no selector covers three ports, put 0 on a clear port of
each and 1 on the port of the possible 2 contact. On the 1
contacts the moving entry goes from 1 to 2 to 0, and the
selector follows the second turn. On the 2 contact the moving
entry becomes 1 and stays there. Both stationary rows are safe.
Thus the asserted three contacts are forced.

Now **turn 0 and 1 fixing 2, then turn 0 alone fixing 0**.
The defect changes from $(0,1,2)$ to $(1,0,2)$ to $(2,0,2)$.
The pair of $M_1$ changes from $0,0$ to $1,1$ to $2,1$ with
singleton 2. On $M_0$ the entry at 0 stays 2 and then becomes
1, agreeing with the singleton.

At the first step avoid 2 on the ports of the two 1 contacts at
0 and on the common port at leaf 1. At the second avoid 0 on the
port of the 2 contact at 0. One initial permutation per guard
suffices. If the guards coincide, the only possible conflict
would put the leaf's common port at the 2 contact of terminal 0.
That port already carries 0 and 1 at the leaf. Thus each guard
avoids 2 on at most two ports and 0 on at most one. Shared rows
are safe too.

### Branches and cycles

If 0 receives both other edges, rename 1 and 2 so $M_0$ has
pair 2. Both 1 and 2 must be banned at 0, since only two
selector places remain. Thus $M_1$ has pair 0 and ban 2.
The defect exhausts the other 0 place, so $M_2$ has pair 1
and ban 0. Terminal 1 is a leaf. Indeed if 0 pointed at 1,
then at 1 the turn fixing 0 is allowed and the incoming pair
uses an active place. The preceding two-step turn works again.
On $M_2$ the entry at 0 becomes 0 and stays there. At 0 only
one possible 1 contact and one possible 2 contact remain, so
the selector choices are easier. Monochromatic rows at 0 are safe
since leaf 1 has no spare place.

In a directed three-cycle write the edges as $1\to0\to2\to1$.
The two-mark test above forces each terminal to send the color of
its destination. Each has the three selector contacts of the
second case. In the turn starting with 0 and 1, terminal 1
has just one active contact, of color 0. The same choices work
unless this contact lies on the port of the 2 contact at 0 on
the same guard. Such a conflict prevents the only possible shared
selector edge between these terminals, of color 2, since at 1
its two 2 contacts are on the other ports. If all three cyclic
attempts fail, one guard carries nine distinct rows. It has room
for six.

These cases suffice whenever an edge enters a terminal in a
connected graph. Indeed a leaf pointing to a terminal gives one
of the first two cases, or that terminal receives both edges.
With no such leaf and no vertex receiving two edges, any terminal
cycle is a separate component, hence must use all three terminals.

### The star

It remains that all three arrows end at a common nonterminal $D$.

If the three pair colors are distinct, so are the bans. For
each leaf try turning it with $D$ fixing its ban. At $D$ at
most two selector contacts are active. At the leaf only its
common port is active. Failure needs both contacts at $D$ on
the two other ports of that leaf's guard. If all attempts fail,
the three two-element sets of contacts among at most three rows
intersect pairwise. So one selector serves all three leaves.
It would need at least $3\cdot4+3$ stationary incidences on at
most six edges.

Otherwise rename so the pairs of $M_0,M_1,M_2$ read $2,2,0$
and the bans read $1,0,1$. Try leaf 1 with $D$ fixing 0.
Failure puts two 1 contacts at $D$ on the other two ports of
$H_1$. Thus the three ports of $H_1$ carry $(1,2),(0,1),(0,1)$.
This is not $H_2$, which needs a port carrying 2 and 0.

Turn $D$ fixing 2, then leaf 2 fixing 1. The two 2 pairs stay
put. The 0 pair becomes $1,0$ and then $1,2$ with singleton 1.
Put 2 on the common port of $H_1$. The one possible spare 0 at
$D$ cannot meet that common port. Put 2 on the common port of $H_2$
and avoid 2 at the spare 0 if it is a selector contact. The
only conflict is a shared 0 edge on that common port. In this
case put 0 there and turn $H_2$ with leaf 2. Its color becomes
2, following the leaf, and the shared edge is good at both
steps. This proves repair for the connected three-terminal case.

## 3. A count for one or two unmarked roots

Here $r_0=3-t$ is 1 or 2. Use the
[owner forest](TRIANGLE_RETURN.md#1-the-forest) and the
[marks and receipts](TRIANGLE_TWO_ROWS.md#1-a-mark-for-a-lost-choice).
Write $n$ for its order, $l$ for internal edges issuing no virtual
mark, $m$ for the marks at an outside vertex and $d$ for its incoming
doubled edges. Counting multiplicity gives

$$
M=\sum m=6+n-r_0-l,\qquad \sum d=3n+r_0.
$$

The [local proof](TRIANGLE_TWO_ROWS.md#2-paying-for-the-excess-over-the-marks)
works without any restriction on the number of roots or on the
number of mixed stationary rows. In the heavy case we retain only
that both stationary pairs read the owner's incoming color. Its
identification as 0 in the earlier argument used the two-row
hypothesis. For clarity, three or more marks cannot give $d>m$.
Four doubles leave room for only two real marks, or one double
contact on a single port and no real marks, the latter already
excluded by the two-choice argument.

Let $w=\sum\max(m-d,0)$, $h$ count heavy vertices, $j$ owners
paying twice, and $u$ owners paying nothing. The number of
receipts is $n+j-u$. Each repeated receipt is a mixed pair at a
nonterminal with $m=2,d=3$. Each heavy vertex consumes two real
marks at a nonterminal. Hence $h\le2$. As before,

$$
\begin{aligned}
3n+r_0+w &\le M+n+j-u+h,\\
n+j-u+2j+h &\le M,\\
4j+2h+t &\le M.
\end{aligned}
$$

In particular
$$
n+u+l+w+2r_0\le6+j+h,\qquad
n+2j+2l+w+3r_0\le12.
$$

Two refinements are useful.

**Every parent costs a unit of $u+l$.** A parent cannot pay a
heavy receipt. A constant pair forces every child to read the
sixth edge's color, so no child edge issues a mark. For a mixed
receipt at $D$, suppose all child edges issue marks. The owner's
sixth edge must meet $D$ by the receipt rule, so the original
single edge also meets $D$. There are three doubles at $D$.
At least one real mark is needed. Otherwise a shallowest doubled
parent would have a strict ancestor meeting $D$ twice on its
single port, by the no-real-mark argument. That ancestor cannot
be our owner, which itself sends doubles there. There is no room
for another such pair of contacts.

So the sixth place at $D$ is a real mark. Fix a color different
from the owner's incoming color and from that one real ban.
One of its two different doubled colors is active. Only one
active contact at most lies outside the guard. Use
[Direct](TRIANGLE_BOUNDARY.md#2-two-tests-with-a-prescribed-fixed-color)
on this owner. The virtual mark from its own child is irrelevant
when we stop at the parent, and there is no room for an earlier
double contact on a single port. This is a repair.

**A repeated receipt uses either two real marks or two virtual
marks from one parent of the payer's incoming color.** Three
doubles and the payer's sixth edge leave just two places.
The payer is a leaf, so if either mark is virtual, another
owner uses both places on its single port. The two bans differ.
Indeed for every free fixed color the three-double argument
finds an owner of that incoming color with at least two of the
three doubles. There can only be one such owner. Thus the
issuing parent uses two different child colors and its sixth
edge must read its incoming color. Both remaining places read
that color. The mixed pair from the payer excludes both its
doubled colors there, proving the assertion.

## 4. One marked terminal

Suppose $r_0=2$ and $n\ge3$. If $n=3$ there is only one possible
virtual mark, so $4j+2h\le5$ by the second refinement. The
inequalities of §3 and $u+l\ge1$ give

$$
n=3,\quad j=0,\quad h=2,\quad w=0,\quad u+l=1.
$$

For example $n+2j\le6$ gives $j\le1$, and $n\ge4$ would
require $j+h\ge3$, contradicting $4j+2h+1\le n+4-l$ and
$n+2j\le6$.

The two heavy vertices must share a mixed row since each needs
two of the three rows. Their two owners therefore have the same
incoming color. They are the two leaves, one a root and one a
child of the remaining root. All other doubles come directly
from that remaining root, so they can only reach vertices with
real marks. The remaining two real marks include the marked
terminal. If just one is there, that terminal takes no double
by the [root turn](TRIANGLE_TWO_ROWS.md#4-where-can-the-four-doubles-go).
Indeed its defect color differs from the root color, and no
earlier guard is involved. This contradicts $w=0$. If both
are there, all three remaining doubles must reach it, impossible
by the terminal test for three doubles (or by lack of space
if there is also a virtual mark). Thus **only the roots remain**.

### Eight edges

Name the roots 0 and 1 and the marked terminal 2. Normalize one
assigned row at 2 to pair 0 and ban 1. All eight doubles must
land among the six real marks. The following small local count
is checked by `Census.census`. It uses only the six agreeing
occurrences and the two roots, irrespective of the system order.

Record the numbers of doubles of types
$(0,1),(0,2),(1,0),(1,2)$, with owner first. They must sum
coordinatewise to $(2,2,2,2)$. Use the following necessary tests.

* At a singly marked nonterminal every double has the color
  omitted by its mark. Otherwise fixing the omitted color gives
  at most three active contacts including a double. Failure of
  Clear and Direct forces two doubles on the same owner, contrary
  to the one-mark rule. Two doubles must come from the root
  reading the pair color.
* At a multiply marked nonterminal allow zero or any one
  double. For two or more, enforce the six places and two uses
  per color. For each unbanned $z$, either all doubles read $z$,
  or at least two come from root $z$. Indeed an unused selector
  has at most two contacts. A guard blocking Clear needs three
  active contacts, so Direct forces its owner to read $z$.
  Only its sixth edge can be active on its single port. With
  four doubles all must come from that root.
* At terminal 2 allow at most two doubles. One mark permits
  none. If 2 is unbanned only doubles of color 2
  are possible, since an active double gives a joint root turn.
  If 0 is unbanned the singleton test fixing 0 requires
  $2,1,1$ on three distinct ports of a guard. All marks must
  use pair 0, so with multiple marks there are exactly two.
  If a double is present, this must be guard 0 since guard 1
  cannot put two 1 edges on different ports. Both doubled
  ports must occur and the third port may contribute either
  1 or 2. Thus the two possible nonzero vectors are
  $(2,0,0,0)$ and $(1,1,0,0)$, both requiring a ban of 2.

For reproducibility, the shape list groups the two ends of each
of rows 0,1,2 by vertex, starting with the terminal containing
row 0. A group has no repeated row. Up to interchanging rows 1
and 2 there are 17 shapes. Equivalently partition the six ends
without loops, label the first group by the terminal, and sort
the rest. `Census.coverage` checks the list by inserting each
remaining end in every legal position. It encodes each group
by its three-bit mask and counts the nonterminal masks in base
eight. There are at most five, so this also has no carries.
The checker tries both other rows independently in the
six possible ordered pair/ban colors. It encodes the vectors in
base 16, low digit first. At most six groups contribute at most
two each to any digit, so there is no carry.

The only shape left is
$[0],[0],[1,2],[1,2]$. At each of the two parallel ends $D,E$
the vector is $(1,0,1,1)$, encoded by 4353. The checker filters
one of these identical groups, which suffices by symmetry.
The three-double rule forces the sixth edge of guard 1 at
both, exhausting them.

**Turn root 1 and $D,E$ fixing 0.** Both stationary pairs are
internal. So are all four doubles of guard 1 and its sixth edge.
Put 0 on a doubled port of guard 1 and on the single port of
guard 0. The two crossing 1 edges of guard 0 and the original
single of guard 1 are safe. This repairs the defect.

## 5. Two marked terminals

There is one root. Write $p$ for the number of parents.
By §3, $p\le u+l$.

Suppose first that $p=1$. There are at most five owners. With
five the root has four children, two of each doubled color.
It issues four marks, two marks, or none, since the test depends
only on the child color. A repeated receipt cannot use virtual
marks. It needs two different bans, which would issue all four
marks at that vertex instead of two. Thus $2j+h\le2$, since
only four nonterminal real marks are available. The excess
inequality now forces $u+l=1$ and $w=0$. In particular $l=0$.
But four marks at one vertex waste at least one. A vertex
receiving virtual marks has at most three doubles by §3.

With at least two parents, the inequalities give $n\le5$,
and equality requires $p=2,h=2,j=1$. Indeed $n\ge5$ requires
$j+h\ge3$ and $n+2j\le9$. The bound $4j+2h+2\le n+5-l$
excludes $j=2$ with $h\ge1$,
and then $j=1,h=2$ forces $n\le5$.

The heavy vertices now consume all four nonterminal real marks.
Both receipts of the repeated payer must therefore be virtual.
By §3 their two issuing parents have the incoming color of the
same payer. They are different parents because one parent issues
all its marks at the same vertex. But the only two parents in
this tree are the root and a child of the root, of different
incoming colors. This proves $n\le4$.

## 6. Verification boundary

[TripleGroups.lean](../proofs/bk9-core/TripleGroups.lean) proves
`group_turn` for arbitrary stationary rows and selector edges
given the component and clear-port conditions. It also checks
the inequalities, the local leaf colors, the eight-edge census
and the parallel outlet turn.

[TripleCluster.lean](../proofs/bk9-core/TripleCluster.lean) checks
the local turns and selector choices of §2, the orientation
classification on normalized connected data, and the arithmetic
of §5. In `orientation` use 3 for the single possible outside
vertex. The `isolated` alternative is a disconnected edge to
that vertex. Both finite checks use kernel reduction.

The forest construction, derivation of the local inequalities
and the passage between actual incidence data
and the checked hypotheses are paper arguments. The results
are not end-to-end Lean theorems about the original systems.

    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleCascade TripleReturn TripleBoundary TripleTwoRows TripleGroups TripleCluster; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
