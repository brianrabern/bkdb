# Local geometry of a witness

[ThreeEdges.from_ore](LocalGeometry.lean) proves
`OreInput → ∀ k, 9 ≤ k → Bridge.BKat k`. The non-Ore branch of the
[simultaneous board](SIMULTANEOUS.md) is complete. There are still
two kinds of Ore obstruction in this shorter proof.

Write $J$ for a 5-critical witness on $W$. A low has degree four and
a high has degree five. All highs are releasable. A high has no room
for an omitted edge on its side. The releasable vertices form disjoint
cliques there, by separation of their supports.

## Suppress only the original fours

A detachable four is a four-vertex shore of a separating pair with
two contacts from each endpoint. Criticality makes it a clique.
Overlapping fours coincide. Suppressing one four inserts an edge
between original highs. The other four consists of lows, so its
contacts are unchanged. Its opposite shore is still nonempty by
minimum degree four. The cut cannot reverse orientation, since that
would require three contacts into a four that still has only two
per endpoint. See [DetachFour](DetachFour.lean).

[Suppress](Suppress.lean) inducts on the union of the prescribed
interiors. It never enlarges that union to include a newly exposed
four. Each step preserves criticality, and a reduced Ore graph would
lift to an Ore graph. Each retained vertex either keeps its entire
neighbourhood or drops from five to four. Every added edge has two
original high ends. [SurvivingHighs](SurvivingHighs.lean) identifies
the reduced highs exactly and proves that any nonempty suppression
leaves a former high among the lows.

## Why some high sees two highs

Here is the argument for any non-Ore 5-critical graph of maximum
degree five. Suppose the highs induce a matching and isolated vertices.
Write $l,h$ for the low and high counts. The [density theorem](../bk9-core/Proof/CriticalDensity.lean)
gives $l-h≤2$. Each high sees at least four lows, so
$2e(L)≤4l-4h≤8$. If the lows were bipartite we could use two colours
on each side. Hence the lows contain a triangle $T$, since an odd cycle
of length at least five would already use too many edges. Lean takes
a minimal non-bipartite set and counts its degrees in [FourLowEdges](FourLowEdges.lean).

In every four-colouring outside $T$, the two exterior contacts of
each triangle vertex must have distinct colours, and the same pair
of colours occurs at all three vertices. Otherwise the triangle
extends. This is the [common list lemma](../bk9-core/Proof/CriticalLists.lean).

Colour the highs with colours 0 and 1, and the remaining lows with
2 and 3. There is at most one low edge left. If one row sees another
low, all three must, which costs three edges. Thus all contacts are
high. Each row sees a matched pair, since two nonadjacent highs
could be given the same colour by flipping a matching component.

Now take a high $x$ meeting $T$. It cannot see all three vertices.
Its unique mate would have to accompany it everywhere, giving a
five-clique containing a high. **Recolour $x$ with 3.** This works
unless there is a remaining low edge and $x$ sees both its ends.
Indeed we can give 3 to an end missed by $x$ and 2 to every other
remaining low. The triangle would see colour 3 in some rows and
miss it in others. Consequently every high meeting $T$ sees both
ends of that edge. There are at least two different matched pairs,
so either end sees four highs and its low mate, a contradiction.

[MatchingPalette](MatchingPalette.lean), [TrianglePalette](TrianglePalette.lean)
and [HighFork](HighFork.lean) formalize the recolouring and count.
The starting density observation also appears in Wang §6.1.

## The census

[MarkRows](MarkRows.lean) chooses a designated end and its fixed low
triangle once per reserved row. Adjacent surviving highs read the same
row, so these choices are consistent. Set aside the designated ends.
The independent set consists of the other ends and the isolates.
All remaining highs are live. A high with two high neighbours lies
in this last class together with both neighbours, giving the required
three live highs. [HighPartition](HighPartition.lean) accounts for the
partners and the degree bound in the equality case.

At a low shared by triangles of two different designated ends, the
two ends leave just two contacts for both triangles. Thus the triangles
coincide. A third end cannot fit. [OwnedTriangles](OwnedTriangles.lean)
counts distinct triangles by the size of their sets of owners.
[SuppressionCensus](SuppressionCensus.lean) verifies every field of
the census for **any** permitted choice of two low neighbours per
live high. [nonOre_shape](LocalGeometry.lean) removes the last degree
hypothesis using the preceding recolouring argument.

## The Ore return

[OreSlack](OreSlack.lean) avoids enumerating the seven forms. A
releasable low sees a clique of highs closed under high adjacency.
It cannot belong to the peeled triangle and remains eligible
under reduction. At the first split above nine, splitting in the
old triangle is blocked by high clustering. Otherwise an eligible
low must be a common neighbour of the new tip and the old high it
receives. Adjacent highs have at most one common neighbour. Thus
above nine there is at most one releasable low, and an omitted host
edge would need two. [OreWitness](OreWitness.lean) proves both facts.

[TerminalTip](TerminalTip.lean) gives the first-return contradiction
above nine whenever a tip of a low triangle and an adjacent high are
both movable. Its three triangle neighbours rule out detaching the
tip, and the entering vertex must miss a triangle vertex. The return
then has at most three boundary edges.

At nine the tips are detachable. Here we can improve the move rule.
In the [tree argument](PERSISTENCE.md) it suffices that every branch
touching the departing tip contains its remaining release mate. When
a branch cuts off just a four, the three vertices left over see both
nonadjacent tips. None can release, so the mate is in the branch.
This is [Departure.covers](TreeBarrier.lean). The two disjoint branches
are impossible because both would contain the mate. This proves
persistence for the enlarged move system.

The four vertices outside the triangle and tips form a clique, two
seeing each tip. If one of them releases, every other release in the
four must see the same tip, by separation. Thus the opposite pair
is fixed. When the release and its tip are movable,
[terminal_nine](NineReturn.lean) makes the exchange. The returning
witness loses the triangle, the opposite tip, and the fixed pair.
At most two vertices remain, contradicting the return bound.

## What remains

The exact open input is [OreInput](LocalGeometry.lean). Exclude an
Ore witness at a sink satisfying [OreResidue](OreResidue.lean).

* At nine, either no low releases, or exactly one does and its edge
  to its tip has a nonmovable end. Indeed, two releases in the four
  would give three mutually adjacent releases with their common tip,
  whereas a nonmovable end has only one adjacent release.
* Above nine some terminal tip sees a high. Every such edge has a
  nonmovable end.

In both cases a nonmovable end on the specified edge has a true twin
across the cut, a six-clique carrier, and just its mate as an adjacent
release. The one-low bound therefore holds at **every** order at a
sink. [ore_induced](OreResidue.lean) concludes that every such Ore
witness is induced. The no-release case at nine still needs a way to
start an exchange. For the other cases the missing step is to exclude
the twin obstruction or obtain a different move.
