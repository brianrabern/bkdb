# One colour certifies extension

[Removing a join](JOINTS.md) extends the three-change argument to arrivals in different components.

[The certificate](BoundaryCertificate.lean) · [Three simultaneous changes](BoundaryTripleMove.lean) · [The leaf theorem](BoundaryDivergence.lean) · [Three low components](BoundaryFourPieces.lean)

Let $G$ be a 5-critical graph of maximum degree five. Suppose the
degree-five vertices (highs) induce a nonempty disjoint union of
triangles. The other vertices (lows) have degree four. Take the
components induced by the lows. Suppose each high has its three
low neighbours in exactly two components. Draw an edge between
these components for each high.

**Theorem.** There is an Ore separation if either

* some component has just one neighbour in the underlying simple graph, or
* there are at most three components.

The first assertion needs the two-component hypothesis only at the
highs touching the indicated component. In both cases Lean gives two
smaller critical children. The number of vertices in a component is
unrestricted. The [earlier circuit proof](LINK_CIRCUITS.md) left open
double contacts along odd paths of bridges. We allow all such paths.

Here is the point that lets us compare moves in different triangles.

## A single colour

Let $P$ be a nonempty connected piece with boundary $R$. Give each
vertex of $P$ a list by deleting the colours of its neighbours in $R$
from four colours. Suppose its degree in $P$ plus its number of
neighbours in $R$ is at most four. A boundary assignment *extends*
if these lists colour $P$. We test only the lists, so the boundary
itself may have edges whose propriety is checked separately.

**Certificate lemma.** For each extending assignment $c$ there are
a colour $a$ and integers $k,w_x$ such that
$$
  k+\sum_{x\in R:\ d(x)=a} w_x
$$
belongs to $\{0,1\}$ for every nonextending assignment $d$, and
lies outside $\{0,1\}$ for $c$.

In particular, we can rearrange the other three colours on the boundary
in any way that keeps the colour class of $a$ fixed. Extension persists.

**Proof.** Call the displayed expression a test. Suppose $c$ passes
every test that all failures pass. Then every equality of two tests
in a given colour that holds on all failures holds on $c$ as well.
Apply the hypothesis to their difference and its negative. We may
assume there is a failure, by considering the constant test 2.

At a vertex $v$ start with the test
$$
  1-|\{x\in R\cap N(v):d(x)=a\}|.
$$
In a failure the boundary neighbours of $v$ have distinct colours,
since a surplus at one vertex suffices for extension. So the test is
the indicator of availability of $a$. It also gives 1 for the colour
used at $v$ by any extension of $c$.

Now split a failed assignment at a cut vertex $v$. Its list at $v$
partitions into the lists blocked by the two sides. Each side still
fails with its share of the list. We can compute each share by tests.
Indeed, on one side choose integer vertex weights $u$ summing to zero
on each nontrivial block and with $u_v=1$. Such weights are obtained
by [rooting at $v$](BoundaryPath.lean). The weighted sum of the list
indicators for any colour is zero by [cancellation](BoundaryWeight.lean).
So its indicator at $v$ on that side is minus the weighted sum at the
other vertices on the side. This is another test, with the same
coefficients for all four colours.

Evaluate the tests at $c$. They still have values 0 or 1, and the two
shares still add to the old indicator. Follow a proposed extension
of $c$ into the side that keeps its colour at $v$. Continue to a block.
On a block the lists of each failure are constant. These equalities
persist at $c$. The size of this common list is unchanged as well,
since summing a test over all colours always gives $4k+\sum_x w_x$.
Thus the proposed colouring of the block can be renamed into the
common list of an actual failure, a contradiction. A lone vertex
has an empty list in every failure and gives the same contradiction.
$\square$

[The tests](BoundaryScore.lean) · [Splitting](BoundaryForms.lean) · [Induction](BoundaryInherit.lean) · [Conclusion](BoundaryCertificate.lean)

## Three changes

Start with an extending assignment. Suppose three changes, at three
different boundary vertices, each destroy extension when made alone.
They may use different spare colours.

**Making all three changes together restores extension.** Indeed, let
$n$ be the original value of the certificate, and $b_1,b_2,b_3$ its
values after the individual changes. Its value after all three is
$$
  b_1+b_2+b_3-2n.
$$
If $n\le-1$ this is at least 2. If $n\ge2$ it is at most $-1$.

Moreover, every change involves the certificate colour $a$. The other
colour cannot be the same in all three changes. Otherwise these are
three independent applications of one transposition. The
[binary closure lemma](BoundaryBinary.lean) says that some pair of
boundary vertices protects the successful assignment under that
transposition. At least one of the three changes misses both vertices.
Hence **one colour is used in exactly one change**.
[Lean](BoundaryPrivateColour.lean)

## How many highs can join the same two components?

Recall that a high responds at $D$ if for some balanced weighting of
the lows of $D$ the sum on its neighbours there is nonzero. In every
colouring of $G-D$ the total boundary weight in each colour is fixed.
A single contact responds. Draw the arrow $P\to D$ when its high
responds at $D$. Every link has a direction and possibly both. A
one-way arrow lies on no directed circuit by the
[return argument](BoundaryDirection.lean). In particular parallel
links always have a common direction.

Suppose three pairwise nonadjacent highs all give arrows $P\to D$.
Colour $G-D$. Give each high a spare colour avoiding its two high
neighbours. Each change alone must spoil $P$, since otherwise we
recover a colouring of $G-D$ changing just one responsive high on
the boundary of $D$. Make the three changes together. They are
compatible, and $P$ extends. At $D$ use the colour occurring in just
one change and a weighting detecting that high. Its total changed,
a contradiction.

Thus between two components there are at most two high triangles.
By the [three-trial lemma](THREE_TRIALS.md) neither can contribute
all three vertices. So there are at most **four** parallel highs,
and equality means two adjacent pairs.
[Lean](BoundaryParallelBound.lean)

## The two directions of a leaf

Assume there is no separating pair. Each component has at least three
high neighbours. Suppose all highs at $D$ join it to the same $P$.
If links run both ways, the [two-component comparison](BoundaryLinks.lean)
allows at most two. We have two remaining possibilities.

**All arrows enter $D$.** Every contact at $D$ is single. There are
exactly four by four-edge-connectivity and the parallel bound.
In a colouring of $G-D$ their colours must be all equal or all distinct
by the [four-edge cut lemma](../bk9-core/Proof/FourCut.lean). Since
they form two adjacent pairs they are all distinct.

Take the certificate colour for extension over $P$ on the remaining
boundary. One of the four highs has that colour. Change its mate to
a spare. This leaves the certificate colour untouched, so $P$ extends.
We changed a single responsive high at $D$, a contradiction.
[Lean](BoundarySources.lean)

**All arrows leave $D$.** Each high at $D$ has two neighbours there
with cancelling weights. We first show that $D$ contains a low leaf.
In an end block $B$ with attachment $v$, some vertex $x\ne v$ has a
high neighbour since $G-v$ is connected. If $D$ itself is a block
use it as $B$ with any $v$. The singleton case cannot have double
contacts. If $|B|\ge3$, take a third vertex $z$. Put weights $1,-1$
at $x,z$ and zero elsewhere. The high must also see $z$. Instead put
$1,-1$ at $x,v$ and extend the weights through the remaining blocks.
The high sees only $x,z$, so now it responds. Hence $B$ is an edge.
[Lean](BoundaryLeaf.lean)

A low leaf has three high neighbours. Colour $G-P$ and try changing
each to its spare. Every trial must spoil $D$. Thus the three colours
at the leaf are distinct in each trial. They were already distinct,
since each pair is left alone in one trial. Hence all three changes
use the same fourth colour. The three-trial lemma gives a contradiction.

This argument works even if the arrows land at different components,
provided they can reach a common destination without returning to $D$.
Start with that destination uncoloured and [move the hole](BoundaryMove.lean)
back to each landing point in turn, starting afresh each time.
The boundary of $D$ is preserved. A spare may depend on the path,
but the leaf forces it to be the same fourth colour.
[Lean](BoundaryLeafMove.lean)

This proves the [leaf theorem](BoundaryDivergence.lean).

## Why three components cannot suffice

A terminal class consists of mutually reachable components with no
arrow leaving the class. We need three observations.

1. Every terminal class has an incoming arrow from outside by the
   [four-contact count](BoundaryIncoming.lean). A singleton terminal
   class needs two different outside neighbours by the leaf theorem.
2. A component with no incoming arrow reaches at least two terminal
   classes. Otherwise the three arrows at its low leaf could reach
   the same terminal class and hence a common destination.
3. Two components $P,D$ cannot feed each other with no other arrows
   entering them. Their responsive highs are then exactly the same
   set, of size at most two. In a colouring of $G-D$ one responsive
   high alone is impossible. With two, their colours must agree.
   Indeed a colour missing from the responsive highs has weight zero,
   so all colour totals vanish. Move the hole to $P$ by changing one
   of the two highs. Now they must agree at $P$, which is impossible.
   [Lean](BoundarySourcePair.lean)

With at most three components there cannot be two terminal classes.
One would be a singleton with at most one possible neighbour outside
both classes. Thus every component has an incoming arrow by (2).
There are one or two components outside the unique terminal class.
They must receive arrows from each other, contrary to (3).
This proves the [three-component theorem](BoundaryFourPieces.lean).

The case of more components remains open. For example, the directed
conditions alone allow two sources feeding two sinks. Realising that
pattern would require the same high-triangle colouring to satisfy all
four boundaries. None of the arguments above uses critical density.
