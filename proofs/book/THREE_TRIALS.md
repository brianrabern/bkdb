# Three moves to the same spare colour

[Recombining lists](BoundarySpare.lean) · [Moving the hole](BoundaryMove.lean) · [The triangle theorem and Ore separation](BoundaryTriangle.lean) · [Earlier circuit argument](LINK_CIRCUITS.md)

[One colour certifies extension](ONE_COLOUR.md) proves an Ore separation when the simple graph of low components has a leaf or there are at most three low components, assuming each high meets exactly two.

Let $G$ be a 5-critical graph of maximum degree five whose degree-five
vertices (highs) induce a nonempty union of disjoint triangles. The
remaining vertices (lows) have degree four. A component below means
a component of the graph induced by the lows.

**Triangle theorem.** The three vertices of a high triangle cannot
each meet exactly the same two components $P,D$.

In particular there is **no** such critical graph with just two
components in which every high meets both. This holds even with a
separating pair. The local theorem puts no restriction on the contacts
of the other triangles. It allows arbitrarily long paths of low bridges.

Why should a triangle matter? Colour $G-D$. The triangle has a spare
colour $a$. If each vertex of the triangle meets $D$ once and $P$
twice, changing any one of them to $a$ allows us to colour $D$.
So all three changes must spoil $P$. The point is that a connected
piece with degree lists cannot be spoiled in these three ways at once.

## Three trials

**Lemma.** Let $P$ be a nonempty connected graph with its lists obtained
from four colours by deleting the colours of neighbours on a fixed
boundary. Suppose each internal degree plus the number of boundary
neighbours is at most four. Start with a colouring that extends over
$P$. Choose three boundary vertices of distinct colours, each having
at most two neighbours in $P$. Try changing them, one at a time,
to the same spare colour $a$. At least one trial extends over $P$.

Here we concern ourselves only with extension over $P$. In the application
each trial is proper on the boundary as well.

**Proof.** Suppose all three trials fail. We use the
[degree-list facts](BoundaryLists.lean). In a failed trial all lists
are tight, since one surplus colour suffices on a connected graph.
At a cut vertex the list partitions into the two lists blocked on
the respective sides. On a block the lists are constant. These facts
apply recursively, with bridges treated as blocks.

For each colour $b\ne a$ read its availability from a fixed trial
leaving the $b$-coloured boundary vertices alone. Call the resulting
set of colours at $v$ its old list $Q(v)$. At the outset this is
the original list with $a$ deleted. The original boundary colours at
each vertex are distinct, since any repeated colour would survive in
a trial, giving a surplus there. Thus the original lists too are tight.

Follow an original extension $f$. At each vertex we have

$$
 f(v)\ne a \ \Longrightarrow\ f(v)\in Q(v),\qquad
 f(v)=a \ \Longrightarrow\ |Q(v)|<d_P(v).
$$

Split at a cut vertex. Form the old lists on both sides by reading
each colour from the same trial as before. These lists partition
the old list at the cut vertex. If it uses $a$, at least one side
inherits the strict inequality since the degrees add. Otherwise follow
the side receiving its colour. The display still holds throughout
the chosen side. Continue to a block or a single vertex.

We need one observation about how the three trials compare. For any
$b\ne a$, trials leaving $b$ alone agree about $b$ everywhere. The
remaining trial can differ from them at **at most two vertices**.
Both assertions persist under splitting. Indeed, in a failed list
assignment, membership of $b$ at any one vertex is determined by its
membership at all the others. This follows on a block by constancy,
and across a split by first determining the contribution from the side
away from the vertex. Hence a new discrepancy at a cut vertex requires
a discrepancy strictly inside the discarded side. The number cannot
increase. [Lean](BoundarySpread.lean)

A single vertex contradicts the display. On a block the old list is
constant, say $Q$. If the block has at least three vertices, the
two-discrepancy bound and constancy imply that every trial contains
$Q$ throughout the block. On a bridge choose a trial leaving alone
the at most two non-spare colours used by $f$ on its ends. In either
case one trial contains every non-spare colour used by $f$. If $f$
uses $a$, the strict inequality leaves room in that trial's common
list for a colour unused by the other colour classes. Rename $a$ to
that colour throughout the block. This colours a failed trial on the
block, a contradiction. $\square$

[Lean, the induction](BoundaryThree.lean) · [Lean, the boundary application](BoundarySpare.lean)

## Where can the three branches go?

For a high $x$ meeting exactly two components $P,U$, draw an arrow
$P\to U$ when $x$ responds at $U$. This means that for some integer
weights summing to zero on each nontrivial block of $U$, the sum over
the neighbours of $x$ in $U$ is nonzero. A single contact always
responds. A double can fail to respond only if its ends are joined
by an odd path consisting entirely of bridges.

**Moving the hole.** Given an arrow $P\to U$ labelled $x$ and a
colouring of $G-U$, change $x$ to the spare
colour of its triangle. We can now colour $U$ and leave $P$ out.
Indeed every failure at $U$ prescribes the same sum of boundary
weights in each colour by the [boundary equation](LINK_CIRCUITS.md).
Changing $x$ breaks the equation. No other high changes colour.

**No convergence.** Suppose all three vertices $x_i$ of a high
triangle give arrows $P\to U_i$. There is no component $D\ne P$
reachable from all three $U_i$ by directed paths avoiding $P$.
Paths of length zero are allowed, and the paths may overlap.

Colour $G-D$. Try the three changes to the spare colour on the
boundary of $P$. The lemma gives an index $i$ for which $P$ still
extends. Move the hole backwards along the chosen path from $D$
to $U_i$. Every high used on the way meets just the two consecutive
components, so the boundary of $P$, including the triangle, is
unchanged. Move the hole once more, to $P$, using $x_i$. Now the
boundary has exactly the colours of the successful trial. Fill $P$.
This contradicts criticality.

[Lean, transport](BoundaryMove.lean) · [Lean, no_convergence](BoundaryTriangle.lean)

To deduce the triangle theorem we need only orient the three links
alike. Every link admits at least one direction. A one-way arrow
cannot lie on a directed circuit. Indeed, at its tail the returning
high responds and the departing high does not. Take the first return
and apply the [two-port comparison](BoundaryCircuit.lean). Changing
the returning high can be repaired along the path with at most the
departing high also changed at the tail. A zero weight there cannot
replace the lost nonzero weight. Thus if one link is one-way, no
parallel link admits the reverse direction. This proves the theorem.
[Lean](BoundaryDirection.lean)

## What a graph without an Ore separation would need

Now assume that **each high meets exactly two components**. If there
is no separating pair, take a terminal strongly connected class $A$
of the arrows. Then

* at least four distinct highs cross the cut of $A$,
* every crossing has a single contact inside and a double outside,
  closing an odd path of bridges outside, and
* from any one outside component, at most two vertices of any one
  high triangle cross into $A$.

The second assertion follows from terminality, and the third from
no convergence. For the count, a singleton class has only single
contacts inside, so use four-edge-connectivity. Otherwise all links
within the class work in both directions. There are two distinct
components in the class at each of which all internal links lie
pairwise on circuits. To find one away from a prescribed component,
grow a largest connected set containing the prescribed component with
an internal link leaving the set. Take the other end of that link.
All its internal neighbours are in the set. Repeat starting there.

At either end the [circuit argument](LINK_CIRCUITS.md) gives at most
two internal links. There are at least three high neighbours since
there is no separating pair. If just one comes from outside, the
two internal links have equal or opposite weights by the circuit
comparison. Give the single incoming contact's low vertex weight one
and extend the weighting. The sum over the three highs is odd. Yet
summing the boundary equation over the four colours gives four times
the sum of the low weights. Thus each end receives at least two
outside highs. The two sets of highs are disjoint. $\square$

[Lean, the count](BoundaryIncoming.lean) · [Lean, sparse_cut_ore](BoundaryTriangle.lean)

Consequently, excluding cuts with these three properties forces an
Ore separation, with two smaller critical children. In particular
this holds if at most three highs close odd bridge paths. The open
case includes four incoming highs supplied in pairs by different
triangles. The three-trial proof needs three distinct old colours
and one common spare on the same outside component. The cut count
alone does not supply them. The general Ore separation and the
removal of density from the book proof remain open here.
