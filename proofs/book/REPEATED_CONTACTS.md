# Which repeated contacts can cancel?

[Separation theorem](BoundarySeparation.lean) · [Odd cycles](BoundaryOdd.lean) · [Previous four-contact argument](BOUNDARY.md) · [What BK needs](BALANCE.md)

[Why a third return is impossible](LINK_CIRCUITS.md) proves an Ore separation when each high meets exactly two low components and no double contact closes an odd path of low bridges.

Consider a 5-critical graph of maximum degree five. Suppose its vertices
of degree five, the highs, induce a nonempty union of disjoint triangles.
Call the other vertices lows. A port of a low component $D$ is a high
with a neighbour in $D$.

**Theorem.** Suppose there is no separating pair. Then there is a low
component $D$ and a port $x$ such that **each edge from $x$ to $D$**
belongs to an odd cycle of one of the following forms.

* From $x$ enter $D$, take an odd path inside $D$, and return to $x$.
* From $x$ enter $D$, take an even path inside $D$ (possibly of length
  zero), and leave by a neighbour $y$ of $x$ in its high triangle.
  Close the cycle by $yx$.

The low path can be taken induced. There may be chords to the highs.
The Lean predicate [Route](BoundaryPath.lean) constructs the low path
from vertices and edges by concatenation at cut vertices. The two
pieces meet in just the joining vertex and have no edges between their
interiors. [Returns](BoundaryOdd.lean) gives the closing edges.

In particular, if every repeated contact has even one incident edge
to its component avoiding both forms, there is an Ore separation.
Here a repeated contact means its high triangle sends at least two
edges to the component. The conclusion gives two smaller critical
children. It does not assert that the children are Ore.

## A stronger version using weights

Give the vertices of $D$ integer weights summing to zero on each
nontrivial block, including each bridge. For a lone vertex the
weight is unrestricted. For a port $x$ let

$$
s_x(w)=\sum_{v\in D\cap N(x)} w_v.
$$

We regard $s_x$ as a function of the weights. A port is visible if
$s_x$ is nonzero and differs from $s_y$ for every other port in its
high triangle. The tests may use different weightings. We also count
a port whose triangle sends just one edge to $D$.

**Separation criterion.** If every port is visible, there is an Ore
separation. In fact, without a separating pair some *one* low
component has at most three visible ports and has a repeated contact
where either $s_x=0$ or $s_x=s_y$ for an adjacent port $y$.
[Lean](BoundarySeparation.lean)

For a low component consisting of one nontrivial block, take the
difference of any two coordinates. A zero means $x$ sees the entire
block. Equality means that $x$ and $y$ have exactly the same neighbours
in the block. For a lone vertex only the latter case is possible.
[Lean](BoundaryBlock.lean)

**Why an odd cycle?** Start at any low neighbour $i$ of the offending
$x$. Give $i$ weight 1. In each block reached from a weighted vertex
put the opposite weight at one neighbour and zero elsewhere, passing
the weights on at cut vertices. Equivalently split the component at a
cut vertex, root the far piece at the joining vertex, and scale its
weights by the weight already there. Every nonzero weight is the sign
$(-1)^r$ of an induced path of length $r$ from $i$.
[Construction](BoundaryPath.lean)

Without the first kind of cycle all neighbours of $x$ in $D$ have
nonnegative weight, with a positive contribution at $i$. Without the
second kind all neighbours in $D$ of any high mate have nonpositive
weight. This distinguishes $x$ from zero and from every mate at once.

## Proof of the separation criterion

The point is to let the components interact even when all their
equations taken together are dependent.

1. **One colour.** In a failed extension the outside colours at a low
   vertex and the lists of its incident blocks partition the four
   colours. For each colour $a$, sum the vertex weights where $a$ is
   on a block list. The sum vanishes, block by block. Thus

   $$
   \sum_{x\text{ a port of }D,\ c(x)=a}s_x(w)=\sum_{i\in D}w_i.
   $$

   [Lean](BoundaryWeight.lean) proves this directly by splitting lists
   at cut vertices. Switching two colours inside a high triangle
   changes this sum by the difference of the two affected weights,
   using zero for an absent port. A switch containing a visible port
   therefore repairs a failure. [Lean](BoundarySignal.lean)

2. **Which switches count?** Use the first bits from the
   [freezing lemma](BoundaryFreeze.lean). A switch consists of the one
   or two vertices in a high triangle with the same first bit. Keep a
   minimal family of live components that cannot all be repaired by
   second-bit flips. Each can be the sole failure in this family.
   Flip a switch containing a visible port in such a failure.
   The binary closure lemma gives a comparison with another switch
   sufficient for success. The comparison must involve the switch
   just flipped, since the old assignment failed.
   [Lean](BoundaryPrivate.lean)

   **Two visible ports of this component cannot share a switch.**
   Each member of a paired switch meets at most one live component.
   If both meet this one, the switch is private. Repair this failure
   last, leaving all the others repaired, contradicting minimality.
   [Lean](BoundaryMinimal.lean)

3. **Three ports suffice.** Deleting two highs cannot separate $D$,
   so there are at least three ports. If there are just three, one
   sends at least two edges by four-edge connectivity. Its switch
   appears in at most two requests. This is automatic for a paired
   switch, and a singleton sending two edges has at most one further
   visit. Thus each request uses at least four switches, or three
   including one used at most twice. Every switch occurs at most
   three times and any two occur together at most twice, by freezing.

   Partition the switches and count requests whose comparisons all
   lie within parts. Each such request meets any part in zero or at
   least two switches. Charge half the number met, rounded down,
   except that a three-switch request pays two in its one part.
   Each request pays at least two.

   A part of size $n$ can receive at most $2(n-1)$. This is immediate
   for a singleton or pair. For $n\ge3$, let $m$ count three-switch
   requests inside the part and $l$ count switches used at most twice.
   The incidence count $I$ satisfies $3m\le I\le3n-l$ and $m\le2l$.
   Twice the charge is at most $I+m$. An overrun therefore requires
   $m\ge n+l-2$. These inequalities force $n=3,m=2,l=1$.
   But two triples on the same three switches exhaust every pair,
   leaving no room for a further charge.
   [Lean](BoundaryTriples.lean)

   Thus the trapped requests number at most the identifications in
   every partition. Choose one comparison per request in a forest
   and satisfy the prescribed parities along its trees. This contradicts
   the choice of the minimal family. [Lean](BoundaryExtend.lean)

## A small test and a limitation

[Run the example](boundary/check_repeats.py) with Python and NetworkX.
It constructs two 4-connected graphs on 24 vertices, with four high
triangles and six low edges. Both have the same six binary rows of
rank three. Every low edge receives two single contacts and two pairs.

If each pair goes to opposite ends of its low edge, the weights $+1,-1$
distinguish the two ports. All six ports are visible. If each pair
goes to the same end, their weights agree and only two ports are
visible. Both graphs are four-colourable. So a local cancellation is a
necessary condition here for a critical obstruction without a
separating pair, and can occur in a perfectly colourable graph.

The general problem is still open. We need to exploit criticality in
the presence of these cancellations. The four-colouring argument also
uses the three low neighbours available at each high in a triangle.
It does not cover arbitrary mixtures of high cliques.

Run `./check.sh --compare` to include the new theorems in the dependency
audit. The [earlier note](boundary/boundary.pdf) gives the first-bit
argument and the binary closure proof on pages 7–8.
