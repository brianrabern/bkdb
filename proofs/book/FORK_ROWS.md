# Two arrows with a common head

[The overlapping fives](CommonHead.lean) · [Paths and forks](PathFork.lean) · [Choosing the groups](BundleRows.lean) · [Critical consequences](AgreeRows.lean)

The [path argument](OPEN_FIVES.md) needed the rows we selected to be
disjoint. We can drop that assumption. The key is to ask what
a **failed** colouring tells us about choosing the arrows for a
successful one.

In [Lean](AgreeRows.lean) the theorem is `colour_mixed`.
Let $G$ have maximum degree five. Call the vertices of degree four
lows and the rest highs. Suppose the highs induce disjoint cliques.

**Theorem.** Choose $m=3$ if the high cliques have order at most
three, or $m=4$ if they have order at most four. We can four-colour
$G$ if every low component $D$ passes one of the following tests.

* Some set of at least two highs sends at least $m$ edges into $D$
  and would have to be monochromatic in any failed extension.
* In a two-connected set $B\subseteq D$ there are at least $m$ lows
  with no low neighbours outside $B$, each seeing two highs. Between
  them they see at least three distinct highs.

Here a failed extension over $D$ means an assignment of four colours
to the highs that leaves no proper colouring of $D$ avoiding the
colours at its high neighbours. For this test we allow even an
assignment that conflicts on high edges.

Write the two high neighbours of each selected low in a row. For the
second test, a failed extension means that all the rows have the same
two distinct colours. This follows from the
[common list argument](ContactMix.lean).

[Counting selected cycles](CYCLE_PACKING.md) extends the argument to
partial recolourings, allowing arbitrary other low components.

## Let a failed colouring choose the groups

Suppose the first test fails. Take **any** assignment to the highs
that fails to extend over $D$. One exists, since otherwise the first
test holds vacuously with all the contacts. Split the contacts of the
selected rows according to their two colours. Each group meets every
row, so each has at least $m$ contacts counted with multiplicity.
We use this assignment just to choose the groups. We can forget it
as soon as they are chosen.

Buy one outgoing place for each group. Use the
[previous Hall calculation](OPEN_FIVES.md), with no discard bin.
In detail, each high has two places. Charge half at each end of an
old high edge, and up to $1/m$ per contact towards the agreement
sets and groups. A high with $d$ high neighbours pays at most
$d/2+(5-d)/m\le 2$. Round by [Hall](TwoGroups.lean). As before, the
old edges and the single comparisons for agreement sets can be
chosen to contain no five-clique.

Take the two reserved tails $x,y$ of a component of the second type.
They are distinct since the groups are disjoint.

* If $x,y$ never occur together, take rows $xv,yu$. Use either
  $y\to x\to u$ or $x\to y\to v$. As in the path proof, the other
  entries $u,v$ may coincide.
* If $xy$ is a row, **some row misses both**. For suppose every row
  meets $xy$. Take the set of all partners of $x$. It contains $y$
  and thus meets every row, including the rows missing $x$. In any
  failed extension all these partners agree, since their colour must
  be the other colour of the pair. If $x$ has two different partners
  the first test holds. The same goes for $y$. Otherwise every row
  equals $xy$, contrary to the three distinct contacts.

For the second case take such a row $zw$. Use a fork
$$
x\to z\gets y\qquad\text{or}\qquad x\to w\gets y.
$$
Either choice rules out a common palette of size two. A repeated colour at either row also works.

It remains to show that the forks and paths can be used together.

## What can replace a five?

Minimise the number of fives as before. Suppose an arrow of a fork
belongs to a five $W$. Say $x,z$ are in $W$. Change the common head
from $z$ to $w$. The edge $xz$ disappears since each pair in $W$
had exactly one arrow and the new edges cannot restore $xz$.
By minimality some new five $B$ appears.

**One tail in the five.** Suppose $y$ is outside $W$. At most one
arrow now leaves $W$. Thus $B$ misses $W$ and uses $yw$.
As in the path proof, in the original orientation $W\cup B$ is
closed. Give $x,z$ colour zero in $W$ and $y,w$ colour zero in $B$,
using $1,2,3$ on the other vertices of each. The row $xy$ has a repeat.

**Both tails in the five.** Here $B$ meets $W$, and $w$ lies outside
$W$ since otherwise $W$ would still be closed. Write $k=|B\cap W|$.
At least $2k-\binom{k}{2}$ arrows must leave $W$ from this intersection.
The only two possibilities for those arrows are $xw,yw$, so both
tails belong to the intersection and $k=4$. The vertex that dropped
out must be $z$, since $xz$ is gone. Thus
$$
B=(W-z)+w.
$$
In particular $w$ points to the two vertices of the intersection
other than $x,y$, since $x,y$ point to it in the new orientation.
Its own arrows did not change.

Return to the original orientation. Colour $W$ with $x,z$ zero and
the others $1,2,3$. Give $w$ colour zero too. This respects every
other arrow and gives a repeat in $zw$. Once again the union is closed.

These repairs fit the maximal closed set argument without change.
For clarity, suppose $W$ misses a previously coloured closed set $A$.
The other tail $y$ cannot lie in $A$, since it points to $z$.
The switch leaves $A$ closed. The new five misses $A$ since it
contains at least one of the changed tails. So we can adjoin the
whole repair. Colour the rest by the [extension lemma](ClosedArrows.lean).

## Consequences for critical graphs

Take a 5-critical graph of maximum degree five, with no separating
pair and at least three highs. Each whole low component has at least
three distinct high contacts, since deleting two cannot separate it
from a third high. A tree of low fours passes the first test for
either value of $m$. At least four edges leave it and all their high
ends agree in a blockage. A low cycle of length at least $m$ passes
the second test with the whole cycle as its block.

Thus, when the highs induce disjoint cliques, we get the following
[Lean consequences](AgreeRows.lean).

* With high cliques of order at most three, **some low component is
  neither a cycle nor a tree of fours**. This allows any mixture of
  high isolates, edges and triangles.
* With high fours allowed, if every low component is a cycle or a
  tree of fours, some component is a low triangle.

No assumption on five-edge cuts was needed. In particular, the rows
$ab,ac,de$ and $ab,ab,cd$ that escaped the earlier test are covered
when $m=3$. Low edges with three entries per row, general low block
trees, and triangles when $m=4$ are still obstacles to the
[excess bounds](CUTS.md). The unconditional BK theorem still uses
critical density.
