# Moving a blank through a high triangle

Let $G$ be a finite simple graph of maximum degree at most five.
Call vertices of degree five high and the others low. Suppose the
highs induce disjoint triangles. Each vertex of a high triangle $Q$
has three neighbors outside $Q$, all low. Count these as nine
contacts, with repetitions. A **common neighbor** is a low adjacent
to all three vertices of $Q$.

There are two useful ways to get past a triangle. With two common
neighbors we can remove it. With none we can always move a blank
through it. One common neighbor is where these two arguments miss
each other. In some cases we can add a leaf and use the
[four-clique theorem](LOW_SLIDES.md).

## What is proved

**Theorem.** Suppose each high triangle $Q$ satisfies one of the
following conditions.

1. It has at least two common neighbors.
2. It has a common neighbor $x$ of degree four. Every vertex outside
   $Q+x$ has at most one neighbor in $Q+x$. The fourth neighbor of
   $x$ is low and is not a common neighbor of any high triangle.

Then $G$ is four-colorable unless it contains a $K_5$. In particular,
the only 5-critical graph in this class is $K_5$.

Both kinds of triangles can occur together. The theorem allows edges
among the lows and has no bound on the order. See
[cleanColor and critical](../proofs/bk9-core/TriCore.lean).

**Reduction.** To prove four-colorability for all $K_5$-free graphs
with high components of order three, it suffices to treat graphs
in which *every* high triangle has at most one common neighbor and
*some* high triangle fails condition 2. This is
[coreReduction](../proofs/bk9-core/TriCore.lean). We work with the
coloring problem because removal need not preserve criticality.

**Blank lemma.** In a graph that is not four-colorable, take a proper
four-coloring with just one low vertex $x$ left blank. Prescribe the
first slide from $x$ to any neighbor $i$ in a high triangle $Q$.
We can get the blank to a different low through $Q$ in at most three
slides unless $x$ is a common neighbor and all six other contacts
have the color missing on $Q$. This exception is exact. If each low
meets $Q$ at most once, we can reach **two distinct** other lows
with the same prescribed first slide, on separate runs.

The blank lemma needs only the local high triangle hypothesis.
In a 5-critical graph the required starting coloring exists at
every low. The lemma does not assume that the other low vertices
are independent.

## Removing a triangle

Suppose $u,v$ are common neighbors. They are nonadjacent, since
otherwise they complete a $K_5$. Each has at most one neighbor off
$Q$. At each $i$ in $Q$ denote the third low neighbor by $t_i$.
Put $P=\{t_i:i\in Q\}$.

Delete $Q$. We may also join any two distinct vertices of $P$ by
an edge provided this creates no $K_5$. Neither end increases its
original degree, and every surviving high keeps exactly its original
neighbors. Thus we can induct on the number of highs, even when
other high components are four-cliques with single contact.

If $|P|=1$, the three common neighbors are independent. Color the
smaller graph and give them all a color avoiding their at most
three remaining neighbors. Use the other three colors on $Q$.

Suppose $|P|>1$. If we can join some pair, color the smaller graph
with that edge. Now $P$ uses at least two colors. Give $u,v$ a
common color $d$ avoiding their at most two remaining neighbors.
We want to use the other three colors on $Q$. Each vertex forbids
at most one of those colors, the color of $t_i$. Each list has
size at least two and their union has size three since $P$ is
not monochromatic. So we can choose distinct representatives.

What if **every** pair creates a $K_5$? Each vertex of $P$ has
at most three neighbors left. For every pair these must be exactly
the same three vertices, spanning a triangle $R$. Consequently
each vertex of $P$ had only one neighbor in $Q$, so $|P|=3$.
Each vertex of $R$ already has five neighbors in $R\cup P$.
Thus $R\cup P$ is a whole component after deletion, disjoint from
$u,v$ and their remaining neighbors. Color the smaller graph
without adding an edge. The vertices of $P$ all have the color
missing on $R$. Permute colors in this component so that this
color is the one chosen for $u,v$. Now restore $Q$.

This proves the removal step. Repeating it leaves the triangles
with at most one common neighbor. If there are none, the
[four-clique theorem](LOW_SLIDES.md) finishes the coloring.

## Why a leaf helps

For the theorem, before doing any removals give each $x$ in
condition 2 a private leaf. This makes $x$ high. The enlarged
four-cliques have single contact, no edge joins different high
components, and the triangles in condition 1 remain unchanged.
Leaves create no five-clique. Remove the remaining high triangles
as above, apply the four-clique theorem, and restrict the coloring
to $G$. In a 5-critical graph a five-clique exhausts the graph.

## The blank lemma

A slide from the blank to a neighbor copies that neighbor's color
into the blank and erases the neighbor. It is legal precisely when
the color occurs once in the neighborhood of the blank.

Every blank sees all four colors, or we could finish. At a low
blank every neighbor can donate. At a high blank exactly three
neighbors can donate and the other two have the same color.

Slide from $x$ to $i$. Write $d$ for the color originally missing
on $Q$. Suppose there is no immediate exit to a different low.
The three donors at $i$ must be $x$ and the other two vertices of
$Q$. They carry the three colors other than $d$. Both remaining
neighbors therefore have color $d$.

We can now slide to either other vertex $j$ of $Q$. Again, if
there is no exit, the only possible donors are the two colored
vertices of $Q$ and $x$. Hence $j$ is adjacent to $x$, and both
its other contacts have color $d$. Trying both choices of $j$
proves the exception claimed above.

Conversely, in this configuration each triangle vertex sees two
copies of $d$ outside $Q+x$. No rearrangement confined to $Q+x$
can make either copy a unique donor there. This blocks exits
through triangle vertices. It says nothing about leaving through
the fourth neighbor of $x$.

### Avoiding a specified exit

Suppose $x$ and a specified low $y$ each meet $Q$ at most once.
Assume every exit within three slides ends at $y$. After the first
slide, every available pivot $j$ in $Q$ must be adjacent to $y$.
Indeed, after pivoting, at least one of the three donors is low,
and $x$ is not adjacent to $j$.

If $y$ meets $i$, no such pivot is possible, leaving only $x,y$
as donors at $i$. If $y$ misses $i$, both other triangle vertices
must be available pivots, so both meet $y$. Either way we have a
contradiction. This works even when other lows meet $Q$ twice.
With single contact everywhere, find one exit and then avoid it.

## What is missing

**Update.** [Paying for the ninth contact](NINTH_CONTACT.md)
now excludes a search confined to two new exits under single
contact. Without single contact it forces a wall or a fourth
departure edge counting the return. The following explains the
limitation of the original local lemma.

The two exits are distinct vertices. They need not be in distinct
low components by anything proved here. Even two components of
boundary four supply only eight units against nine possible
contacts. The [four-clique count](LOW_SLIDES.md#the-count) also
needs protection against another clique claiming the same component.
The local lemma alone supplies neither that protection nor a way
to pay for a ninth reachable contact. Triangles with repeated
contacts pose a further problem. The full triangle case of
[Conjecture 12.1](HIGH_CLIQUES.md#2-the-conjecture) remains open.

## Lean verification

All results are in `Reopen.Door.Clear.Tri`.

* [TriPeel](../proofs/bk9-core/TriPeel.lean) preserves degrees of surviving highs and their neighborhoods. It retains the deleted vertices as isolates.
* [TriForce](../proofs/bk9-core/TriForce.lean), [TriExtend](../proofs/bk9-core/TriExtend.lean) and [TriDouble](../proofs/bk9-core/TriDouble.lean) prove the forced component, extension, removal and induction.
* [TriLift](../proofs/bk9-core/TriLift.lean) and [TriCore](../proofs/bk9-core/TriCore.lean) prove the leaf construction, coloring theorem, critical corollary and reduction.
* [TriBlank](../proofs/bk9-core/TriBlank.lean) and [TriFork](../proofs/bk9-core/TriFork.lean) prove the exact obstruction, validity of the resulting colorings, avoidance and two exits.

From `proofs/bk9-core`, run `lake env bash verify-tri.sh --replay`
with Mathlib available. The [script](../proofs/bk9-core/verify-tri.sh)
builds the modules in a fresh directory, reports axioms and replays
the exported theorems with Lean, Lean4Lean and Nanoda.
