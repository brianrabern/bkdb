# Seven static graphs

**Theorem.** Up to isomorphism there are eight 5-Ore graphs of maximum
degree at most five whose highs induce disjoint cliques. Exactly seven
admit groups as in [Lemma F](STATIC_SHORT.md). Consequently those seven
are the entire list of 5-critical graphs satisfying the static hypotheses.

| Order | Shapes of the high graph | Ore types | Static types |
|---|---|---:|---:|
| 5 | Empty | 1 | 1 |
| 9 | Two isolated vertices | 1 | 1 |
| 13 | Two edges, or one edge and two isolated vertices | 3 | 3 |
| 17 | Three edges, or a triangle and three isolated vertices | 3 | 2 |

The starting point is the order bound of [A353, XV §4](../proofs/bk9-candidates/A353-v2.pdf).
The count distinguishes the extra types noted in [§45](TOWARD_BK9.md).
The proof below uses only the low-split conclusion of Lemma G for the
eight Ore types. Lemma F is needed only for exhaustiveness beyond Ore graphs.

## Think of splitting the original five vertices

A low split replaces a degree-four vertex by two nonadjacent high *tips*,
divides its four old neighbours two apiece, and adds a fresh triangle of
lows seeing both tips. This is the balanced Ore composition with K₅.
Use [Lemma G](STATIC_SHORT.md#lemma-g-in-three-paragraphs) to start with
K₅. All intermediate high graphs are induced subgraphs of the final one.

**Once a tip takes a high neighbour it must take that high's whole
component.** Indeed they now belong to one clique. Each tip has only
two places, so a high clique can never grow past three.

Call the original five vertices the roots. Consider the first split
of a nonroot, in some fresh triangle. Both tips of that triangle must
still be isolated among the highs. The row sees no other highs, and
the tips are nonadjacent. But once two roots split, every split root
has an edge to every other split root, distributed between their tips.
So a nonroot can first split only at step two.

In this exceptional split each old tip goes to a different new tip,
giving two disjoint high edges. No low can now split. A remaining root
sees just one old tip, a new triangle vertex sees the two new tips,
and each remaining vertex of the first triangle sees three of the four
highs. Each misses the mate of a high it sees. There is just one type,
by symmetry.

Otherwise only roots split. If r roots split, **the edges between their
tips are the edges of Kᵣ**, one per pair of roots. Thus we have partitioned
the edges of Kᵣ into single edges and triangles, with each root in at most
two parts, one per tip. Already K₄ has no such partition. A triangle
leaves a three-edge star and without a triangle every vertex needs
three parts. Restricting to four roots therefore gives r ≤ 3.

## Reading off the types

With zero or one split the result is unique. With two root splits the
two tips carrying the high edge each see one of the three remaining
roots. They can choose the same root or different roots. These are two
types, distinguished by whether the high edge has a common low neighbour.

With three root splits there are two possibilities for K₃.

* **One triangle.** The other tip at each split root takes both remaining
  roots. Everything is forced.
* **Three edges.** Each tip takes one of the two remaining roots.
  Fix one remaining root u. For each split root i draw an arrow i → j
  if u sees the tip at i carrying the edge to j. Every vertex has
  outdegree one and no loop. Up to relabelling this is a directed triangle
  or a mutual pair with one arrow into it. The choice of the other
  remaining root reverses the choice at each vertex and preserves the
  type. In the first case neither remaining root sees both ends of any
  high edge. In the second each sees both ends of a different edge.

These prescriptions all work. To realise them, split the roots in any
order, sending an edge to a future split root to its designated tip at
the current root and choosing its other endpoint when that root splits.
Each tip has two old neighbours as required. This gives the eight types.

## Where the static hypothesis bites

Start with the high components themselves as groups. The only lows
needing attention are those seeing three highs.

* In the nonroot split, each of the two such lows sees a complete high
  edge. Put it with that edge, different for the two lows.
* At order seventeen with a high triangle, put both remaining roots
  with one isolated high they both see.
* With three edges and a mutual pair of arrows, put each remaining root
  with the edge it sees in full.

All resulting groups have order at most three. Conversely, for the
directed triangle each remaining root sees one tip on each of three
high edges. A group containing that low and any high must contain the
high's mate too, impossible. This excludes exactly one type. ∎

Two consequences are worth separating.

1. The [high-clique conjecture](HIGH_CLIQUES.md) is equivalent to saying
   that its graphs are precisely the eight above. No high four occurs in
   any of them. A counterexample to that conjecture remains possible.
2. The seven-type list applies to a graph **with the static data**.
   Contractions of protected triangles in a partition witness must be
   checked separately before using this exclusion there.

[Independent enumeration](../research/check_static_types.py) generates all
balanced splits, identifies isomorphic graphs, tests four-colourability
before and after each possible edge deletion, tries disjoint group
extensions and checks that order seventeen has no legal continuation.
