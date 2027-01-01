# Keep just one pair

[The original test](KEEP_ROW.md) · [Lean conclusions](SinkCommonTests.lean)

In the [two-blank equality case](TWO_BLANKS.md), keep the four
occupants $Q$ at two positions in the sink, any distance apart.
Use the same retained fixed set $D$ and the hypotheses of
[the original test](KEEP_ROW.md). We ask whether **every**
critical witness on the new retained side $Y$ still contains $Q$.

Each seat $i\in Q$ has two fixed neighbours, its contacts. Call
the union of their two components in $G[D]$ its wing $B_i$.
The wings are pairwise disjoint. Put
$$
U=\bigcup_i B_i,\qquad H=Y-Q,\qquad E=H-U.
$$
The old colouring $c$ on $U$ gives all eight contacts colour $a$.

## Four obstructions in one graph

Suppose a witness misses a seat. Then for **each** $i$ the exterior
$E$ cannot be four-coloured compatibly with $c$ on $B_i$ alone.

Indeed, such a colouring extends over the other wings. Each fixed
component has a spare colour at its contact since the seat has
been removed. Now both contacts at $i$ have colour $a$. The four
pairs display the same palette in every colouring of $H$, so all
eight contacts have colour $a$. Colour the three remaining seats
with the other three colours, contradicting the witness.
See [one_pair](SinkOnePair.lean) and [restore_row](SinkKeepRow.lean).

For each $i$ take a minimal subset $K_i$ of $E$ that cannot be
coloured against $c$ on $B_i$. Mark $x$ with the set $M(x)$ of
indices whose $K_i$ contains it. The sets $K_i$ may overlap or
even coincide. We never assumed that $E$ was colourable.

If $E-S$ has a colouring compatible with $c$ on $U$, the marks
on $S$ together cover all four seats. We can put both blanks and
the exterior ends of clashes in $S$. These same four tests work
for every choice of $S$ and colouring.

## Where a mark can disappear

For $x\in K_i$, minimality gives
$$
4\le d_{K_i}(x)+|c(N(x)\cap B_i)|.
$$
Otherwise colour the rest and put $x$ back. Sum over the marks at
$x$. Since the wings are disjoint,
$$
\sum_{y\in N_E(x)} |M(x)-M(y)|+4|M(x)|
  \le d_E(x)|M(x)|+d_U(x).
$$
See [FourTests.loss](SinkFourTests.lean).

* If $i$ disappears along $xy$, the single inequality for $i$
  requires $d_H(x)=5$. Indeed, $y$ already takes one of the five
  places. Every neighbour in $U$ must lie in $B_i$, with distinct
  old colours.
* If $d_E(x)\le3$, then $x$ has at most two marks since $d_H(x)\le5$.
  With two it has exactly three neighbours in $E$ and one in each
  of the two wings. All three exterior neighbours inherit both marks.

Consequently, if $S$ consists of vertices of exterior degree at
most three, all in a connected region of $E$ made up of fixed
vertices and vertices of exterior degree at most three, **$|S|\ge4$**.
A double mark would propagate through the region, leaving every
vertex of $S$ with exactly the same two marks. Without a double
mark we need at least four vertices.
See [thin](SinkSplitTests.lean) and [corridor](SinkCommonTests.lean).

## Two blanks force a path

Suppose $S=\{x,y\}$ and both exterior degrees are at most three.
Their marks split the four seats into two disjoint pairs.

**Every witness missing a seat connects $x$ to $y$ inside $E$.**
To see this, colour $E$ by putting the two vertices back greedily,
ignoring the old boundary. This extends to $H$, so the witness
must meet $Q$. A surviving seat needs all four available neighbours,
hence all three surviving seats and their six contacts occur in
the witness. Each included fixed vertex needs every incident edge
in $Y$. This propagates through each of the six components. The
omitted seat's wing is absent by the same argument in reverse.

Each of $x,y$ sees two different wings and so belongs to the
witness. The three surviving seats and their wings form a connected
set of low vertices in it. Its complement is connected by the
[low separator lemma](LowComplement.lean). See
[shore](SinkTestShore.lean) and [linked](SinkTestLink.lean).

Take **any** exterior path between the two. Unless some vertex has
five neighbours in $E$, the path contains **four distinct internal
vertices of degree five in $H$**, one touching each wing. Follow
each mark from the end carrying it until it disappears. The vertex
where it disappears must touch $U$ and can touch only that wing.
Neither endpoint can lose a mark on its first edge.

This is [PairRow.crossing](SinkCommonTests.lean). It leaves open
paths through exterior degree five and paths with all four required
vertices. It also leaves open how to find a compatible partial
colouring with sufficiently few blanks in general.
