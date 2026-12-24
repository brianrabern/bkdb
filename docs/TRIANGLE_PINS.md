# How much has to move if all three paths persist?

In the [triangle problem](TRIANGLE_EXCHANGES.md), let $r$ be the only
rainbow row. Each row reads a port in each of three different triangles.
Every port is read at most twice, **including** $r$. Retain the other
$p$ rows and require that they stay good (at most two colors) throughout.
Write $t$ for the number of triangles and $D=2t-p-1$ for the number of
rows short of saturation. There are $3D$ unused port occurrences.

Suppose no sequence of component exchanges repairs $r$. After each
exchange rename the colors so that $r$ reads $0,1,2$ in order. Look
at the finite set of all normalized colorings reachable from the start.
A port is *fixed* if it has the same color throughout this set. Count
triangles with three, one and zero fixed ports by $R,H,L$ respectively.
Two fixed ports force the third. In particular the three triangles of
$r$ each have at least one fixed port.

**Proposition.** Every such trapped coloring satisfies

$$2t+4R+6D \le 15+20L.$$

This requires no [two-row cut](TRIANGLE_CUTS.md). If every triangle
has a fixed port, then $t\le 7$. At seven, every port must be used twice
and every triangle must have exactly one fixed port. The finite check
below rules out all traps through six triangles, whether or not they
have fixed ports. At larger orders the number of triangles without a
fixed port must grow at least as fast as $(2t-15)/20$.

The proof counts how often a row has to be monochromatic if we can
switch two of its entries independently.

[Moving the third entries](TRIANGLE_FREEDOM.md) strengthens the count
using the number of reachable permutations at each triangle. It also
gives a cut theorem at every order when the third entries of the rows
can move independently of the agreeing pairs.

## Choosing the switches

Call a triangle with one fixed port a *hinge* of type $x$, where $x$
is its fixed color. Call its other two ports moving. In this count
only hinges have ports called moving. We will leave the $L$ triangles
without a fixed port alone during the switches used for the count.

In each normalized coloring and for each color $x$, join the agreeing
pair of triangles in each retained row whose singleton color is $x$.
Call this graph $G_x$. Interchanging the other two colors on any
component preserves goodness and leaves $G_x$ unchanged. The two
terminals of $r$ whose colors differ from $x$ must be in the same
component, since otherwise a single exchange repairs $r$. Call this
the root component. Exchanging on any other component preserves the
normalization. Global renamings are themselves sequences of exchanges.

Set aside the root component and every component containing a triangle
without a fixed port. Each remaining component consists entirely of
hinges of type $x$, since switching there cannot change a fixed port.
Choose the first triangle in each such component in a fixed ordering.
A hinge can be chosen only for its own type. Mark the hinges left
unchosen, and let $q$ count them. Let $M$ count monochromatic retained
rows. Both counts can depend on the coloring.

Across the three graphs there are $3t$ vertices and $p-M$ edges. Count
components from below by vertices minus edges and from above by the
components set aside and those represented by chosen hinges. Thus

$$3t-p+M\le 3+3L+H-q,\qquad q+M+R+D\le 2+2L. \tag{1}$$

For a specified hinge, switch its component in the graph of its type
if chosen, and do nothing otherwise. This is an involution of the
normalized set. Indeed, the graph for that type and the choice of its
representatives are unchanged. For two hinges of the same type we
can likewise switch both components when both are chosen, and do
nothing otherwise. These maps may change choices for other types.

## One row

A retained row reads $k$ moving ports. Say it is *paid* in a coloring
if any of these ports belongs to a marked hinge. At most $4q$ rows
are paid, since each marked hinge has two moving ports with two uses
apiece. Choose a normalized coloring uniformly. We claim

$$k-1\le 8\Pr(\text{row monochromatic})+2\Pr(\text{row paid}). \tag{2}$$

This is immediate for $k\le1$. In an unpaid row every moving entry
can be switched while leaving the other entries alone. Indeed, a
second chosen hinge of the same type is in a different component,
and the switch affects no triangle of another type.

* If two moving entries omit the same color $x$, consider the identity,
  either single switch and the joint switch. On an unpaid row these give
  all four settings with the third entry unchanged. If the third entry
  were $x$, one setting would be rainbow. Otherwise one setting is
  monochromatic. Each of the four maps is a permutation, so the
  probability of being unpaid is at most four times the probability of
  being monochromatic. Now use $k-1\le 2$.
* If $k=2$ and the two omitted colors differ, switching the first hinge
  takes every unpaid state to a paid one. Otherwise switching the second
  hinge before or after the first would give all four settings. Two
  different two-color lists always allow a rainbow with a given third
  color. Thus at least half the states are paid.
* If $k=3$ and all three types differ, the entries cannot all agree.
  Of the agreeing pair at least one can switch to the missing color,
  since they omit different colors. An unpaid state would therefore
  give a rainbow.

Summing (2) over rows gives $\sum k\le p+8\mathbb E(M+q)$.
There are $3R+H+3L=t+2R+2L$ ports outside the moving pairs,
including all three ports of $r$. Counting their uses gives

$$3p+3\le\sum k+2t+4R+4L.$$

Substitute (1) and $p=2t-1-D$ to get the proposition.

## A bound for a piece

Take **any** set $U$ of $u$ triangles each having a fixed port. Write
$R_U$ for the number with all ports fixed, $b$ for the number of terminals in it,
and $d$ for its unused occurrences. Count only the $p_U$ retained rows
meeting $U$, and let $e$ count their entries outside $U$. Then

$$2u+4R_U+3b+2d\le 3e+8\binom b2.$$

Indeed, in each graph keep only components lying wholly inside $U$
and disjoint from its root component. Internal edges cost at most one
component each. Each edge leaving $U$ costs at most one further
component. Across the three graphs at most $\binom b2$ more components
need to be set aside, since a root component wholly inside requires
both its terminals there. Thus with the same choices restricted to $U$,

$$q+M+R_U+2u\le p_U+\binom b2.$$

Here $M$ counts monochromatic rows meeting $U$. The switches used in
(2) fix the exterior, so count only moving entries in $U$. We have
$3p_U+b+d=6u+e$ and $3p_U+b\le\sum k+2u+4R_U+e$.
The same sum proves the bound. In particular a terminal-free piece
of this kind needs at least $\lceil(2u+4R_U+2d)/3\rceil$ exterior
entries. A crossing row can supply one or two such entries.

## The seven-triangle boundary

If $L=0$ and $t=7$, let $n_x$ count hinges of type $x$. Each type
occurs at least once. All $7-n_x$ hinges of other types must belong
to the root component of $G_x$, since otherwise we could change
their fixed ports. Let $E_x$ count all edges of $G_x$ and
$M_x$ the number of all-$x$ retained rows. Then

$$s_x=E_x+M_x-(6-n_x)\ge0,\qquad \sum_x s_x=2.$$

Each color occurs 13 times in the retained rows, so $E_x+M_x$ is odd
by counting occurrences modulo two. Thus each even $n_x$ needs one
of the two units of slack. If all three counts are odd, both units
belong to a single color in each state. This leaves the seven-triangle
case open, as well as the general case with unfixed triangles.

## Finite check through six triangles

**Result.** Every coloring with a single defect on at most six triangles
can be repaired in at most three single-component exchanges, keeping
the retained rows good. The [five-triangle example](TRIANGLE_SWITCHES.md)
shows sharpness.

Pad with unused triangles, discard duplicate good rows and name each
port by its initial color. Take the defect to be A0 B1 C2. There are
$\binom63(27-6)=420$ possible retained rows. Starting with none,
[the search](../research/blockers/triangle_six.cpp) finds a repair by
breadth-first search, keeping the defect readings fixed up to the last
step. It checks goodness at intermediate states and checks the final
coloring directly.

An extension can spoil this repair only by adding a row that becomes
rainbow at some step. Indeed, an added link joining the switched
component to its exterior would become rainbow in that step. If none
does, the same component remains available at every step. Branch on
the available rows that spoil the repair, removing rows that would
use any port a third time.

Initially we can permute the three terminals together with the color
names and independently permute the other three triangles. At each
node the group preserves the chosen rows and the available set. For
a spoiling row, branch on one representative of its orbit. Any
extension meeting this orbit can be relabeled to contain the chosen
representative. Keep the other members available in that child and
pass to the stabilizer. Exclude the whole orbit only for later siblings.
This works even when the particular repair lacks the symmetry.

The run visited **1,165,536,549 search nodes**, with longest repair
three. From the repository root run

    work=$(mktemp -d)
    c++ -O3 -std=c++17 -Wall -Wextra -pedantic research/blockers/triangle_six.cpp -o "$work/check"
    "$work/check"

## What Lean checks

[TriplePins.lean](../proofs/bk9-core/TriplePins.lean) proves (2) from
the indicated permutation witnesses, the rooted edge count from a cut
condition, and the two-use counts from port incidences. The theorem
`obstruction` combines them given the witnesses, roots, marked hinges
and incidence data. The theorem `region` proves the local bound given
its witnesses and rank and incidence inequalities. Constructing these
data from a trapped orbit is the argument above. The six-triangle search
is a separate computation. Conjecture 12.1 remains open.

    cd proofs/bk9-core
    lake env lean -DwarningAsError=true TriplePins.lean
