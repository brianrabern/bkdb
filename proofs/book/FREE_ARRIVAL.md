# Leave one arrival free

[Colouring lemma](BoundaryFlood.lean) · [Private triangles](BoundaryMajority.lean) · [Agreements](BoundaryMany.lean) · [Low leaves](BoundarySplitLeaves.lean)

Can several components feed the same terminal class? The
[single-feeder proof](TWO_FEEDERS.md) used a common certificate
colour for four arrivals. Two feeders can certify extension with
different colours. We can let each keep its own colour if we arrange
the choices in a different order.

Throughout, $G$ is a finite 5-critical graph of maximum degree five.
The highs (degree five) induce a nonempty union of disjoint triangles.
Each high meets exactly two components of the lows (degree four).
We give two sufficient conditions for $G$ to be an Ore composition
of smaller 5-critical graphs. Neither bounds the number of components.

## What is needed from a feeder?

Regard each high as a link between the two low components it meets.
Direct the link towards each end where some weighting summing to zero
on every nontrivial block has nonzero sum on the contacts of that high.
Call such an end *responsive*. A terminal class is a strongly connected
class with no outgoing arrow. An *outer* component belongs to no
terminal class. An *arrival* is a high linking a component of a
terminal class to one outside that class.

Suppose there is no separating pair. By the
[cut lemmas](BoundaryIncoming.lean) every terminal class has at least
four arrivals. Each arrival comes from an outer component, responds
at the terminal end and belongs to just one terminal class.
Indeed it meets the class once and the other component twice. An
arrow from another terminal class would contradict closure.

**Free arrival lemma.** Colour the highs properly with four colours.
Fix the colours of some highs touching outer components. Suppose that

1. every proper colouring of the highs respecting the fixed colours
   extends over each outer component, and
2. every terminal class has an arrival whose colour is free.

Then the whole graph is four-colourable.

**Proof.** Otherwise choose an inclusion-minimal family of low
components whose demands cannot be met together subject to the
fixed colours. It is nonempty and contains no outer component.

Suppose a free link $x$ points from $P$ to $D$ with $D$ in the
family and $P$ outside it. Meet all the demands except $D$.
Change the colour of $x$. It has only two high neighbours so there
is another choice. This repairs $D$. Indeed, if both assignments
failed on $D$, the [boundary equation](BoundaryCover.lean) for the
old colour would hold both times, yet its sum changes by the nonzero
weight of the contacts of $x$. The only other demand that might
change is that of $P$. This contradicts minimality.

So the family is closed backwards along free links. Inside a terminal
class every link is free. Hence the family contains a whole terminal
class. Follow its free arrival backwards to an outer component, a
contradiction. $\square$

[Minimal family in Lean](BoundaryPinned.lean) · [Propagation in Lean](BoundaryFlood.lean)

## When the three highs are adjacent

**Triangle theorem.** Assign to each terminal class $C$ a distinct
outer component $P$. Suppose $P$ meets all three vertices of a high
triangle, none of those vertices meets another outer component, and
at least two enter $C$. Then $G$ has an Ore separation.

The choice of $P$ need not exhaust the outer components. In particular
the third high can lead to a class assigned to a different feeder.

**Proof.** Start with a colouring of the highs extending over every
outer component. To get one, omit any low component in a terminal
class and use criticality.

Here is the local observation. Suppose the current colouring extends
over $P$. Mark any two vertices of its assigned triangle. We can
rearrange the colours on the triangle so that the colouring still
extends over $P$, and one of the marked vertices can thereafter be
recoloured arbitrarily, subject to properness on the highs.

Choose a [certificate colour](BoundaryCertificate.lean) for $P$.
Keeping its colour class unchanged suffices for extension. If the
colour occurs on the triangle, leave its vertex fixed. A different
marked vertex cannot take that colour, so is free.

Otherwise the certificate is the spare colour $a$. By the
[three trials lemma](THREE_TRIALS.md), changing some triangle vertex
to $a$ still allows extension. Take a certificate for this new
colouring. Again we are done if it occurs on the triangle.
Otherwise it is the new spare $b$, distinct from $a$.

Now either omission suffices. Off the triangle nothing has changed,
so every permutation omitting $a$ keeps the first certificate and
every permutation omitting $b$ keeps the second. Put $b$ at a marked
vertex in the original triangle by interchanging two positions if
needed. The other two colours are neither $a$ nor $b$. With those
positions fixed, any legal choice at the marked vertex omits one
of $a,b$. [Lean](BoundaryFace.lean)

Apply the observation once per assigned component. The triangles
are disjoint and have no edges between them. Each touches only its
assigned outer component among the outer components. Thus later
choices preserve all earlier freedoms, even if the certificates
have different colours. Fix every high touching an outer component
except the one freed for each class. Apply the free arrival lemma.
[Simultaneous choices](BoundaryInstall.lean) · [Ore decomposition](BoundaryMajority.lean)

## When two highs can agree

An *offer* at $P$ is a pair of nonadjacent highs sharing a low
neighbour in $P$, each meeting $P$ twice. A high is *compulsory*
if some outer component uses it in every offer there.

**Agreement theorem.** Suppose every outer component has an offer
and at most three highs are compulsory in total. Then $G$ has an
Ore separation.

**Proof.** We want to choose one offer per outer component and leave
one arrival unused at every terminal class. A high can occur in
offers at only one component since it has just three low neighbours.

At each component retain offers on at most four highs without making
any new high compulsory. If two offers are disjoint keep those.
Otherwise keep one offer and, for each end that can be avoided, an
offer avoiding it. Each alternative meets the first pair, so adds at
most one high.

Ignore classes already having an unused arrival. Any $k$ remaining
classes have at least $4k$ distinct arrivals, all among the retained
highs. At least $4k-3$ of them can be avoided individually. Since
$4k-3>4(k-1)$, these choices involve at least $k$ outer components.
Hall's theorem assigns a distinct component to each remaining class.
Ask that component to avoid one such arrival of the class, and
choose arbitrarily elsewhere. [Lean](BoundaryReserve.lean)

The chosen pairs are disjoint nonedges. By the
[agreements lemma](ArrowPairs.lean) the highs admit a proper
four-colouring giving the two members of each pair the same colour.
Fix just these pairs. The shared low neighbour has a surplus colour,
so its whole component extends by degree lists. The free arrival
lemma finishes the proof. [Lean](BoundaryMany.lean)

**In particular**, suppose every outer component is a source (no
incoming arrow). Each has a [low leaf](BoundaryLeaf.lean) with
three high neighbours, and every high it meets has its double
contact there. If each source has such a leaf seeing at least two
high triangles, and all but at most three sources have one seeing
three different triangles, there is an Ore separation. Indeed the
first kind of leaf gives at least two offers with at most one common
high. The second gives all three pairs.
[Lean](BoundarySplitLeaves.lean)

## What remains

With two sources and two terminal classes this settles the case where
both sources have a leaf seeing more than one triangle. It also
settles the case where each class can be assigned a different source
with a triangle sending it two arrivals. Neither argument yet handles
all the possibilities. For example, if the only available triangles
at both sources send two links to the same class, that assignment
can fail. The other class may still receive enough single arrivals
from different triangles. The open question is how to free one of
those arrivals while keeping the first class supplied.

The separation in each theorem is in $G$ itself. Once the assumption
of no separating pair fails, [critical splitting](../bk9-core/Proof/CriticalSplit.lean)
provides the two smaller critical factors. The general
[density question](BALANCE.md) remains open.
