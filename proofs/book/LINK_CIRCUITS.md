# Why a third return is impossible

[Ore separation](BoundaryOre.lean) · [Network lemma](BoundaryNetwork.lean) · [Three returns](BoundaryCircuit.lean) · [Earlier odd-cycle test](REPEATED_CONTACTS.md)

[Three moves to the same spare colour](THREE_TRIALS.md) rules out a high triangle joining the same two low components, even along odd bridge paths. More generally, the three branches cannot meet again away from their source.

Let $G$ be a finite 5-critical graph of maximum degree five whose
degree-five vertices (highs) form a nonempty disjoint union of triangles.
The other vertices (lows) have degree four. Components below are
components of the graph induced by the lows.

**Theorem.** Suppose each high has its three low neighbours in exactly
two components. Then either $G$ admits an Ore separation, or some high
has two neighbours in the same component joined by an odd path consisting
entirely of bridges of that component.

The number of components is arbitrary. The theorem allows odd cycles
through two adjacent highs, including triangles at a common low
neighbour. It also allows odd paths through larger low blocks. The
exception requires a path of bridges, which can be a single edge.
[Lean, `two_piece_ore`](BoundaryOre.lean) gives both smaller critical
children in the separation case.

## Think of a high as an edge

For a component $D$, choose integer weights on its vertices summing
to zero on each nontrivial block, including bridges. A singleton is
unrestricted. Put
$$
s_D(x)=\sum_{i\in D\cap N(x)}w_i.
$$
Call $x$ responsive at $D$ if this is nonzero for some choice of weights.
In every failed extension over $D$, for every colour $a$,
$$
\sum_{x\notin D,\ c(x)=a}s_D(x)=\sum_{i\in D}w_i. \tag{1}
$$
Indeed the outside colours and the incident block lists partition the
four colours at each low vertex. The contribution of a block list to
the sum for $a$ vanishes. See [the list argument](BoundaryWeight.lean)
and [the exterior equation](BoundaryOutside.lean).

Thus a responsive high with two colours available can always settle
$D$. Changing just its colour breaks (1) if the first choice failed.

A high meeting $D$ once is responsive. If it meets $D$ twice, at $i,j$,
the only way it can fail to respond is the odd bridge path in the
theorem. To see this, give $i$ weight 1. Follow the block path towards
$j$. At a bridge we must pass on the negative of the entering weight.
At a larger block put the opposite weight at a third vertex and pass
zero towards $j$. Complete the other branches independently by the
same rule. Thus either $w_j=0$ or only bridges intervene and the parity
determines $w_j$. This also shows why two single contacts with identical
weights must be joined by an **even** path of bridges, possibly of
length zero. [Lean](BoundaryBridge.lean)

Make a multigraph on the components. Use a high $x$ as an edge $DE$
if it meets exactly $D,E$ and responds at both. Keep parallel edges.
Other highs may be present in $G$.

**Network lemma.** In any induced part of this multigraph containing an
edge, some nonisolated component has at most two incident edges in the
part. If there are two, the corresponding highs are nonadjacent in $G$.

## Carry a change round a circuit

Fix $D$ and colour $G-D$. Criticality supplies this colouring and forces
(1) at $D$. For every incident edge $x$ fix a spare colour $a_x$ different
from its present colour and the colours of its two high neighbours.

Suppose edges $x,y$ out of $D$ lie on a common circuit. Start by giving
$x$ its spare colour. We can restore a colouring of $G-D$ changing no
other port of $D$ except possibly $y$.

Indeed, erase the low components on the circuit other than $D$. Proceed
from $x$ towards $y$. At each successive component use the outgoing
high to settle it. This high has at least two choices avoiding its
current high neighbours, and responds at the component. Its only other
low neighbours lie ahead or in $D$. Thus there is no need to disturb
a component already settled. This works even if some of the highs on
the circuit are adjacent. For two parallel edges there is just one
component to settle.

[Lean](BoundaryPeel.lean) reverses the order of deletion. Each step
restores a component together with its outgoing high. The
[reachability argument](BoundaryReach.lean) permits different walks for
different pairs, with no requirement that their interiors be disjoint.

Now use (1) **at the original component** before and after this change.
Fix weights with $s_D(x)\ne0$. Only $x,y$ can have changed the sums.

* If $x,y$ had the same colour, their weights must be opposite.
* If they had different colours, $y$ must replace the lost weight in
  the old colour of $x$. Hence their weights are equal and $x$ must
  take the old colour of $y$.

In particular $x,y$ cannot be adjacent, since $a_x$ avoids the colours
of high neighbours.

Suppose three edges $x,y,z$ at $D$ lie **pairwise** on common circuits.
Keep the same initial colouring and the same weights in the three
experiments. The first two comparisons make all three weights nonzero.
All three colours cannot agree, since three nonzero integers cannot
be pairwise opposite. If just two agree, their weights are opposite
but both equal the third. If the colours are all distinct, the one
spare $a_x$ has to be both the colour of $y$ and the colour of $z$.
This proves [the no-fork lemma](BoundaryCircuit.lean).

## Where to start

In the chosen part take a largest connected vertex set with an edge
leaving it. Let $D$ be the far end of such an edge. Every neighbour
of $D$ in the part is in the set, since otherwise we could add $D$
and still have an edge leaving. Any two edges at $D$ now lie on a
common circuit. The preceding argument proves the network lemma.
Equivalently, each nontrivial block of the multigraph is a bridge or
a cycle, allowing cycles of length two.

Under the hypotheses of the theorem, if the exceptional odd path is
absent, every high is an edge of the multigraph. Apply the lemma to
the whole multigraph. There is a component with at most two high
neighbours. At least three highs exist, so deleting the two neighbours
separates it from the rest. Here we use the usual fact that a critical
graph has no cut vertex. The [critical pair decomposition](../bk9-core/Proof/CriticalSplit.lean)
gives the Ore separation. $\square$

## What survives

There is also a restriction when some contacts fail to respond.
Consider all highs meeting exactly the same two components $D,E$.
If there are at least three such highs, or two are adjacent, **all**
of them send their double contact to the same side, where it closes
an odd path of bridges. Indeed if $x$ responds at $D$ and a distinct
$y$ responds at $E$, the one-step return above forces $y$ to respond
at $D$ as well, and conversely. Every single contact responds.
See [the two simultaneous equations](BoundaryLinks.lean) and
[the bridge conclusion](BoundaryParallel.lean).

If there are only two low components in the entire graph, even allowing
highs that meet just one, [one component has zero weight at every
port](BoundarySilent.lean). Two further local versions are the
[exterior rainbow constraint](BoundaryOutside.lean) and the
[bound for a connected region of zero weight](BoundaryEnds.lean).

The general separation problem remains open. The circuit argument
needs a choice of outgoing high that can settle the current component
without affecting an earlier one. A high visiting three components
can disturb a third one. A high whose double contact cancels need
not settle that component, and a high meeting just one component
provides no link to another. The proof above makes no density estimate.
