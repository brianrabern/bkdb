# Where do we still need density?

[Lean reduction](CoreBalance.lean) · [Two low vertices](../bk9-core/Proof/Partition/LowTips.lean) · [Ore witnesses](PEEL.md) · [Audit](CompareAudit.lean)

Here is one way to finish the shuffle. Call a vertex of degree four
*low* and one of degree five *high*.

> **Sufficient statement.** Let $J$ be a 5-critical graph on more
> than five vertices, of maximum degree at most five. Suppose the
> highs induce disjoint cliques and each vertex outside a four-clique
> of highs sees at most one of its members. If there are at least
> three more lows than highs, then $J$ has a separating pair.

This follows from the critical density theorem. We would like a direct
proof. Conjecture 12.1 would force a separating pair even without the
hypothesis on the numbers of lows and highs.

[Splitting four-edge cuts](CUTS.md) gives a further reduction. We can
require that separating two highs cost at least five, counting each
deleted low and each deleted edge once, if we also prove the weaker
bound of five without the contact condition on high fours.

## Why just these graphs?

We need the same inequality twice in a non-Ore witness, first to
find a high with two high neighbours and then to count the marks.
The two restrictions on high vertices follow from the shuffle.
Adjacent highs have the same opposite four. A clique of four highs
therefore lies in an eight, which an outside vertex meets at most once.

Split at a separating pair $x,y$. As usual the edge child restores
$xy$ and the split child identifies $x,y$. The two tips are high
in the parent, low in the edge child, and their identification is
low in the split child. All other degrees are unchanged. Thus both
children inherit the condition on adjacent highs. For a high four
the only possible problem is that identification might give a vertex
two contacts with the four. In fact neither tip can meet it. A high
outside a high four that meets it would see all four.

Write $d(J)$ for lows minus highs. The degree changes give
$$
d(J)=d(F)+d(K)-5.
$$
A five-clique contributes five, so attaching one preserves $d$.
Every Ore graph consequently has $d=5$. In a non-Ore graph at
least one child is non-Ore. Inductively that child contributes at
most two and the other at most five. This proves $d(J)\le2$ once
we know it for graphs without a separating pair. A graph of order
greater than five without a separating pair cannot be Ore, since
the final composition would supply the pair.

## Two lows and a bridge

There is a less conspicuous use of density in the initial partition
argument. The following observation removes it from both Lean proofs.

**Lemma.** Deleting two nonadjacent low vertices from a 5-critical
graph leaves a connected graph without bridges.

**Proof.** Let the lows be $a,b$. Suppose at most one edge joins
two nonempty shores of $J-a-b$. Put each low on the side containing
more of its neighbours. Unless one is tied, the resulting cut has
size at most three, contrary to criticality.

Say $a$ has two neighbours on each shore. Four-colour $J-a$.
The neighbours of $a$ use all four colours. Of the three colours
different from the colour of $b$, one occurs on one shore among
these neighbours and two on the other. Interchange the first colour
with either of the other two throughout the first shore. Both swaps
fix the colour of $b$. Only the pair of colours on the crossing
edge can spoil that edge, so at least one swap works. Now two
neighbours of $a$ agree and we can colour $a$. $\square$

This lemma needs no degree cap elsewhere. In the partition argument,
if the remainder lies in a tree of fours, it must lie in a single
four, since crossing a tree edge would give the forbidden cut.
The witness has at least six vertices, so the four is full. Either
deleted low completes it to a five, impossible on that side.

## What Lean checks

* [`two_low_cut`](../bk9-core/Proof/Partition/LowTips.lean) is the bridge lemma.
* [`CoreBalance`](CoreBalance.lean) states the sufficient statement
  in contrapositive form. `CoreBalance.extend` proves the induction
  using [inheritance by both children](DeletionCut.lean).
* [`book_of_core`](BookProof.lean) derives BK at every degree from
  `CoreBalance`. The [comparison audit](CompareAudit.lean) checks
  that this implication, the choice of the partition and the Ore
  argument avoid the general critical density bound.
* The unconditional theorem `book` supplies `core_balance` using
  [critical density](../bk9-core/Proof/CriticalDensity.lean).
  This is the remaining dependence.
