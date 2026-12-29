# Which colour pairs must the cut carry?

[Brooks](PaletteBrooks.lean) · [The BK return](TwoExits.lean) · [The shuffle](SHUFFLE.md) · [Testing all replacements](BLANK_PALETTE.md)

Delete a vertex $x$ and divide what remains into two nonempty shores
$A,B$. Colour each shore with $k$ colours. Which colour should we
give $x$?

Let $P$ be the colours missing from its neighbours in $A$, and $Q$
the colours missing from its neighbours in $B$. We could give $x$
any colour in $P$ on the left and any colour in $Q$ on the right.
We have only to make the two choices agree, without spoiling any of
the $q$ edges between the shores.

**Lemma.** Suppose the graph is not $k$-colourable and $q<k-1$.
For *every* pair of proper shore colourings, each pair in $P\times Q$
occurs, in that order, on a crossing edge.

**Proof.** Choose $a\in P$ and $b\in Q$. Rename colours on the two
shores so that $a$ and $b$ are both called red. Give $x$ red. On one
shore cyclically shift the other $k-1$ colours. Unless some crossing
edge has both ends red, each edge spoils at most one shift. There are
more shifts than edges. $\square$

This is [rectangle](PaletteCut.lean). The proof uses the same cyclic
shifts as the [ordinary cut lemma](../bk9-core/Proof/CriticalCut.lean),
with one colour held fixed.

There is a useful distinction here. With **any number** of crossing
edges, start with a single proper colouring of $G-x$. Then $P,Q$ are
disjoint. For $a\in P,b\in Q$, interchange $a,b$ on the left and
give $x$ colour $b$. Some crossing edge must carry $a,b$ in *some*
order. Different pairs require different edges. This is the familiar
Kempe argument, applied to all the pairs at once. Thus even for large
cuts we have

$$
q\ \ge\ |P|\,|Q|\ \ge\
\max(0,k-d_A(x))\max(0,k-d_B(x)).
$$

See [pairs and degree_product](PalettePairs.lean). For small cuts the
first proof gives the direction of each pair and allows us to choose
the shore colourings independently. Both facts matter.

## What one extra neighbour buys

Now suppose $G$ is vertex-critical of chromatic number $k+1$. Choose
the shore colourings by colouring $A+x$ and $B+x$ separately, then
erasing $x$. Both $P$ and $Q$ are nonempty.

For $q<k-1$ the lemma gives
$$
q\ge |P|\,|Q|\ge |P|+|Q|-1\ge 2k-1-d(x).
$$

At equality every crossing edge carries an available pair. **Neither
end of any crossing edge can see $x$.** See [small_cut](PaletteDeletion.lean).

* If $d(x)=k$, every cut of $G-x$ has size at least $k-1$.
* If $d(x)=k+1$, the only smaller possibility is $k-2$.
  Equality forces one available set to be a singleton, since
  $(|P|-1)(|Q|-1)=0$. Up to symmetry $x$ has $k-1$ neighbours
  on one shore and two on the other.

This is the distinction between the regular case and the first return
in the BK proof.

## Brooks

Take a vertex-critical obstruction to $k$-colouring of maximum degree
at most $k$, with $k\ge3$. Delete $x$. No remaining vertex $y$ can
separate the graph. Otherwise each shore of $G-x-y$ needs at least
$k-1$ edges to $y$, more than $k$ in total.

If the obstruction is not complete, take an induced path $xvy$.
Give $x,y$ the same colour. Colour the connected remainder towards
$v$ along a spanning tree, children before parents. At $v$ the
repeated colour saves the last place. $\square$

[The Lean proof](PaletteBrooks.lean) gives the critical form. The
last step is the usual greedy proof of Brooks. The route to the
nonseparating pair here is through the palette inequality.

## The returning witness

At the first return take $k=4$ and let $x$ be the replacement.
Deleting it leaves a nonempty old shore and a nonempty new shore
in the returning 5-critical witness. Each edge between them must
use a different old releasing low, by [capacity](Return.lean).

The replacement has degree at most five. So at least two edges are
needed. If there are just two, $x$ has degree five, neither edge
touches a neighbour of $x$, and the split at $x$ is three and two.

Say the three contacts are in $A$. There is one available colour
on $A$ and there are two on $B$. The two exits therefore start in
the same colour on $A$ and end in the two available colours on
$B$. In every colouring of $A+x$ their starting vertices agree with
$x$. In every colouring of $B$ their two ends and the two neighbours
of $x$ show all four colours. Indeed any colouring of $B$ extends
to $B+x$ since there are just two contacts.

This also explains the Ore split. If both exits start at one vertex
$y$, the two tips $x,y$ are forced equal on $A+x$. On the other
shore the two pairs of contacts use complementary pairs of colours,
so the tips are forced different. Adding $xy$ on the first side and
identifying the tips on the second restores the two obstructions.
If the exits start at different vertices, the same argument forces
**three** vertices to agree. That is the source of the
[artificial edge problem](THREE_ENDS.md).

The revised [TwoExits](TwoExits.lean) uses the palette inequality
for the degree, the low case and avoidance. It retains the existing
four-cut lemma to package the monochromatic and rainbow conclusions.
The proof of Brooks and the return argument use no critical density
bound. The [subsequent step](SHUFFLE.md#where-density-still-enters)
still needs to find a departure with too few usable exits.
