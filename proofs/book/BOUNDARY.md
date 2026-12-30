# What does a boundary force?

[Eight-page note](boundary/boundary.pdf) · [Lean theorem](BoundaryCritical.lean) · [Freezing triangles](BoundaryFreeze.lean) · [The density problem](BALANCE.md)

[Repeated contacts](REPEATED_CONTACTS.md) extends this argument using the weights of individual ports. It gives an Ore separation under a local hypothesis.

A linear dependence can survive even in a 4-connected graph in which
every component can be the sole reason a colouring fails. See page 5 of
the note. There is a way round this. Choose half of each colour first.
The remaining information forced by failure can then be read from
*pairs* of boundary vertices. We get to choose which pair to use.

## Four single contacts

Partition a finite simple graph into $H,L$. Assume

* $H$ induces disjoint cliques of order at most three,
* each vertex of $H$ has at most three neighbours in $L$, and
* each vertex of $L$ has degree four in the graph.

For a component $D$ of $L$, a **single contact** is an edge to a
clique of $H$ that sends exactly one edge to $D$.

**Theorem.** If every component has at least four single contacts,
the graph is 4-colourable. Other cliques may send several edges.
There is no restriction on the blocks inside a component, on the
number of components or on the rank of any family of equations.

In particular, in a 5-critical graph of maximum degree five whose
degree-five vertices induce a nonempty disjoint union of triangles,
some component of the degree-four vertices has **both** at most
three single contacts and two edges to one triangle. Indeed, every
nontrivial cut has at least four edges. This is
[`repeat_clique`](BoundaryCritical.lean).

## Why it works

1. Write colours as two bits. Call $D$ live if, ignoring edges within
   $H$, some completion of the first bits on its neighbours blocks
   extension over $D$. At a port sending one edge, changing just the
   first bit makes a live component cease to be live. With first bits
   fixed, every such port in a live component has a partner with
   whom its second bit has fixed parity in *every* failure.
   See [the count](BoundaryContact.lean) and [the partner](BoundarySwitch.lean).
2. Minimise the number of live components over proper colourings of
   $H$. Group the vertices in each clique by first bit. These groups
   are the switches on which second bits can be flipped independently.
   A paired vertex meets at most one live component. A repeated visit
   to one component uses up a second edge, paying for the possibility
   that a flip leaves that component live. See [the count](BoundaryCells.lean).
3. Two switches meeting the same three live components would both
   have to be singletons in triangles. [Exchange](BoundaryTurn.lean)
   one with a neighbour. The neighbour must pick up three live visits
   or the minimum improves. Freeze the triangle. We can continue at
   a vertex with the new singleton's three visits, if one exists.
   This vertex must be in a fresh triangle. On every earlier triangle
   the singleton either had no twin or now has a paired twin on a
   frozen triangle. The latter can never have three live visits.
   [Maximise the frozen set](BoundaryFreeze.lean) to remove all ties.
4. Each single contact offers a comparison of two distinct switches
   sufficient to restore its component. Include the other ends of
   the comparisons even when they come from repeated contacts.
   [Count within each part of a partition](BoundaryForest.lean).
   The trapped requests satisfy the graphic independent transversal
   condition. [Contract tight families](BitForest.lean) to realise
   one offered parity per component. [Glue the colourings](BoundaryFour.lean).

Pages 7 and 8 give the argument in two pages. The note uses majority
closure to explain the pair property. Lean proves the pair property
directly using a self-dual choice rule on the failed assignments.
[BoundaryLists](BoundaryLists.lean) and [BoundaryBinary](BoundaryBinary.lean)
adapt the connected-list and binary closure proofs from
[`b865802`](https://github.com/brianrabern/bkdb/commit/b865802).

There is also a [weighted version](BoundaryPack.lean) using the earlier
two-private-switch argument. Each high supplies six units and can give
at most three to any one component, at single contacts only. Twelve
units per component suffice with a total deficit of at most eleven.
This can handle components with fewer than four single contacts.

## What remains open

The critical conclusion localises the difficulty to a component with
repeated contacts. Neither endpoint of the repeated edges has been
shown to belong to a separating pair. A short row count somewhere
and a dependence somewhere else need not concern the same components.
The general implication to an Ore separation, Conjecture 12.1, and the
removal of critical density from the full BK argument remain open here.

## Checking the results

Run `./check.sh --compare` from this directory to include the
[dependency audit](CompareAudit.lean). It checks the new graph theorems
for critical density dependencies and nonstandard axioms.

The determinant and two-box arguments on pages 1–6 are on paper.
Run `python3 boundary/check_boundary.py` with NetworkX installed to
check the finite examples, the two-box enumeration and sample signed
expansions. The [source](boundary/boundary.tex) builds with pdfLaTeX.
