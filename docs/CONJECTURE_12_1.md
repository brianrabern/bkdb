# Conjecture 12.1 — a proof by contradiction, with one open step

**Status.** The argument below reduces the conjecture to a covering
problem on the high cliques. Step 7 is open. The one-color test, the
reduction, and the exclusion of two low components when one is a
singleton are theorems in Lean. The [fourth-place argument](MIXED_LEAF.md)
now rules out **all** two-component cases on paper and forces a mixed
vertex with at least three high neighbors. Its exchange and coloring
lemmas are in Lean. The assembly remains on paper.

[Conjecture in the manuscript](../proofs/book/manuscript/paper.tex#L1813) ·
[Formal reduction](../proofs/bk9-core/AgreementTileCover.lean) ·
[Details of the separator argument](LOW_BRIDGES.md)

## The argument

**Conjecture.** Let $G$ be a 5-critical graph of maximum degree at most
five. Suppose its vertices of degree five induce disjoint cliques, and
every vertex outside a four-clique of degree-five vertices sees at most
one member of it. Then $G$ is 5-Ore.

1. **Assume otherwise.** Choose a counterexample of least order.
   Write $H$ for its highs (degree five) and $L$ for its lows (degree
   four). By criticality these exhaust the vertices. The graph has no
   $K_5$, since that would be the whole graph. Deleting any two
   vertices leaves a connected graph by the
   [Ore separation argument](../proofs/bk9-core/AgreementBoundary.lean).

2. **Find a place to start.** Some low $x$ has at least three high
   neighbors. Otherwise take the high cliques themselves as the groups
   in the [static theorem](../proofs/bk9-core/Proof/StaticColour.lean).
   All the high-high edges are internal to these groups. The number of
   outside high neighbors of each low is at most two, and the
   single-contact condition holds on every group of order four. The
   theorem gives a contradiction. [Lean](../proofs/bk9-core/AgreementStart.lean)

3. **Color the highs first.** On each high clique put distinct colors
   from $1,2,3,4$. For a low component $D$ and one color class $X$
   among the highs, make the following test.

   * No vertex of $D$ has two neighbors in $X$.
   * The vertices of $D$ with **no** neighbor in $X$ can be partitioned
     into whole blocks of $D$.

   Count a bridge as a block, and give a singleton component no
   blocks. The empty set has the empty partition. Say $D$ *accepts*
   $X$ if both conditions hold. For example, on a tree the second
   condition asks for a perfect matching of the untouched vertices.
   On a triangle the untouched set must be empty or the whole triangle.

   The word *whole* matters. On a triangle with remaining lists
   $\{1,2\},\{2,3\},\{3,1\}$ each color is available on an edge
   or nowhere. A test allowing smaller edges as tiles would miss
   the coloring $1,2,3$.

4. **The one-color theorem.** A coloring of $H$ fails to extend over
   $D$ **if and only if** $D$ accepts all four classes. The proof is
   below. Consequently a single class failing the test suffices to
   color the component, however the other three classes are arranged.

5. **Obtain an irredundant cover.** For each $D$ take the set of
   colorings of $H$ for which $D$ accepts all four classes. These sets
   cover all the colorings, since otherwise we could extend over every
   component separately. Each set is indispensable. Color $G-D$ by
   criticality. Its restriction to $H$ belongs to the set for $D$ and
   to no other. [Lean](../proofs/bk9-core/AgreementTileCover.lean)

6. **Restrict the cover.** The lows are disconnected. Every high
   clique meeting the neighborhood of $x$ also touches another low
   component. If any low has neighbors in $r$ different high cliques,
   there are at least $r$ low components. If a low is isolated in
   $G[L]$, there are at least three low components. Proofs follow.

   **Further restriction.** [The fourth place and the third component](MIXED_LEAF.md)
   gives at least three low components. Some vertex as in Step 2
   has neighbors in different high cliques. The key move is to
   put a pure leaf into the fourth place of a high triangle,
   freeing a repetition at the next vertex.

   **Simultaneous choice.** Let each component offer every high
   clique participating in a mixed triple of high neighbors at one
   of its vertices. Some family of components must collectively
   offer fewer cliques than its size. Otherwise choose distinct
   representatives, [merge triples and apply Brooks](DISTINCT_CLIQUES.md).
   This [Hall obstruction](../proofs/bk9-core/AgreementMarriage.lean)
   holds for arbitrary order and number of components. If there are
   exactly three, [at least one offers nothing](THREE_OFFERS.md)
   by a further paper argument. If two offer triples, the third
   [cannot be a long cycle](../proofs/bk9-core/AgreementPinCover.lean).
   The [local argument](THREE_PINS.md) and
   [end blocks](THREE_ENDS.md) further force a leaf seeing a whole
   high triangle on paper.

7. **Open.** Rule out this irredundant cover. In concrete terms, assign
   the four colors injectively on each high clique so that **each**
   low component fails the test on **at least one** class. Different
   components may fail on different classes. The precise sufficient
   exclusion statement in Lean is the nonexistence of
   [`TileObstruction`](../proofs/bk9-core/AgreementTileCover.lean).
   This Lean target still includes two-component configurations
   and does not assume the stronger paper restrictions.
   That statement uses only the graph, its paths and degrees, the
   specified structural restrictions including the singleton
   exclusion, and the whole-block tests.

8. **Then** the coloring extends over every low component by Step 4.
   So $G$ is four-colorable. **Contradiction.**

The implication from the missing exclusion to the conjecture is
[`of_no_tile_cover`](../proofs/bk9-core/AgreementTileCover.lean).
It takes the exclusion as an explicit hypothesis. No result here
supplies that hypothesis.

## Why one color suffices

Let $D$ be one component. Put on each vertex the list left by the
highs. These lists have size at least the internal degree. A single
strict inequality lets us finish by coloring toward that vertex along
a spanning tree. Thus in a failure all lists are tight and no low sees
the same outside color twice.

At a cut vertex $v$, split the graph into two connected sides meeting
just at $v$. On either side keep at $v$ the colors that cannot be
extended over that side. There are at most as many as the degree of
$v$ on that side, by the same spanning tree argument. The two lists
must cover the old list at $v$. Their bounds add up to its size, so
they partition it. Each side with its new list is again uncolorable.

Continue down to blocks. On a block the lists must be identical. If
two adjacent lists differ, give one end a color absent at the other
and color the connected remainder toward the other end. Thus every
block $B$ gets a common palette of size $d_B$, the degree of each of
its vertices in $B$. The block cannot be colored with $d_B$ colors.
These facts apply to every block since criticality gives at least one
failure on $D$, by coloring $G-D$. A singleton in a failure has empty
list.

Now follow one color. Its appearances in the lists partition into
whole blocks carrying it, since a cut vertex passes it to exactly one
side. This proves necessity.

Conversely suppose all four tests pass. Choose one tiling for each
color and give a block the colors for which it was chosen. Let $m_B$
be their number. Since no outside color repeats at a low vertex $v$,

$$
\sum_{B\ni v}m_B=d_D(v)=\sum_{B\ni v}d_B.
$$

So $m_B=d_B$ for every block. Indeed, take a noncut vertex of an end
block to get the equality there, subtract that block's contribution
at its cut vertex, and continue.

Suppose we could color $D$ from the lists. Each vertex must take its
color from a unique incident block. At most $|B|-1$ vertices can take
theirs from $B$, since otherwise we have colored $B$ with $d_B$
colors. But

$$
\sum_B (|B|-1)=|D|-1.
$$

One vertex has nowhere to get its color. This proves sufficiency,
including the singleton case.

The Lean proof splits at cut vertices. It
[recovers the sizes](../proofs/bk9-core/AgreementDiagonal.lean),
[recombines the columns](../proofs/bk9-core/AgreementRecombine.lean)
and [realizes any whole-block tiling](../proofs/bk9-core/AgreementWholeBlocks.lean)
as one column of a blocked list assignment. In the last step it
[renames auxiliary colors](../proofs/bk9-core/AgreementTileGlue.lean)
on each side. Those auxiliary lists may use arbitrary natural numbers.
The [actual test](../proofs/bk9-core/AgreementTileTest.lean) uses four
colors. The separate [one-color certificate](../proofs/bk9-core/AgreementOneColour.lean)
also applies to connected pieces of residual degree at most four
outside the critical setting.

## What the other components have to do

**One color per component.** Remove a connected nonempty set $D$ of
lows and color $G-D$. For each remaining low component reserve one
color whose positions on the highs guarantee an extension. Such a
color exists by the one-color certificate. A component that lost a
neighbor to $D$ already has a surplus. Let $K$ be the set of reserved
colors.

At *every* vertex of $D$, the high neighbors colored outside $K$
form a clique. Indeed, if two were in different cliques, interchange
their colors on the first clique. All reservations survive. Restore
the other lows. The repeated color now lets us finish on $D$,
contrary to criticality. The original two colors were distinct for
the same reason.

Thus $r$ mutually nonadjacent high neighbors at one vertex of $D$
require at least $r-1$ components of $G[L]-D$. Taking $D$ to be a
whole component gives the bound in Step 6. The same $K$ works at
every vertex of $D$ simultaneously.
[Lean](../proofs/bk9-core/AgreementBudget.lean)

**Why the high cliques at $x$ are shared.** Take $D$ to be the low
component of $x$ and let $y$ be a high neighbor of $x$. If another
high neighbor is in a different clique, a path in $G-D$ must join
the two. Otherwise we can permute one component to repeat a color
at $x$. The path must leave the clique of $y$ through another low
component.

Otherwise $x$ sees three highs in the same clique. It cannot be a
four-clique by single contact. Hence $y$ has three low neighbors.
If all three lie in $D$, they form a triangle by the
[three-contact lemma](../proofs/bk9-core/AgreementCap.lean). One
is $x$, which has at most one low neighbor. This is impossible.
In either case another low component exists.
[Lean](../proofs/bk9-core/AgreementShared.lean)

**The first case beyond connected lows.** Suppose the components
are $\{x\}$ and $U$. By the bound just proved, the four neighbors of
$x$ lie in at most two high cliques. One would give a $K_5$.
A split into two pairs contradicts the two-swap lemma. In a split
of one against three, the edge to the singleton is a bridge after
deleting $U$. The bridge lemma forces $x$ to see three distinct high
cliques, again impossible. [Details](LOW_BRIDGES.md) ·
[Lean](../proofs/bk9-core/AgreementIsolated.lean)

**Two nonsingleton components.** If a low in the first component
sees two highs in one clique and a third in another, every color
class certifying the second component must contain the third high
and omit the first two. This forces every high with just one
contact in the second component into a four-clique.
[Paper deduction](TWO_TRANSVERSALS.md)

## What still has to be done

The simultaneous theorem gives sufficient conditions for arranging
repetitions. A component may offer no mixed triple at all. Even if
each offers one, several components may rely on too few high cliques.
Step 7 still needs a way to deal with these families, possibly by
using extensions that require no repetition.
