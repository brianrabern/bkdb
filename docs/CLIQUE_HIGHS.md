# A high clique and a tree of low vertices

**Status — argued.** This note has not been checked in Lean.

Paper argument for the question in [§47(g)(2)](https://github.com/brianrabern/bkdb/blob/main/docs/TOWARD_BK9.md)
following §46 of `25099d2`. Not formalised in Lean. The only colouring theorem
used below is ordinary Brooks. All graphs are finite and simple.

## Claim

Let F have maximum degree at most r+1, and suppose that its vertices of degree
r+1 are pairwise adjacent. For **r = 5, 6, 7**, F is r-colourable unless it
contains K_{r+1}.

For **r = 4**, two further obstructions are possible as whole connected
components, namely C5[K2] minus a vertex and Γ of §47(d). We derive their
shapes below. In particular the r = 7 case says that an 8-critical graph
of maximum degree at most 8 with its degree-8 vertices pairwise adjacent
is K8.

## Reduction to a tree of cliques

Suppose F is not r-colourable and contains no K_{r+1}. Take a smallest
induced subgraph M that is not r-colourable. It is connected and has
minimum degree at least r by greedy extension. Its vertices of degree r+1
(the highs) form a clique T of size h, with 1 ≤ h ≤ r by Brooks and the
clique exclusion. The remaining vertices (the lows) induce L. Each high
has exactly q = r+2−h neighbours in L.

Colour T with distinct colours from [r]. Give each low vertex the list of
colours absent from its neighbours in T. Each list has size exactly its
degree in L. The assignment is uncolourable. Moreover L is connected.
Otherwise each component together with T is a proper induced subgraph of
M and its colouring can be permuted to agree on T. The graph L has at
least two vertices since q ≥ 2.

Here are details of the degree-list fact we need. In a connected graph
with lists of size at least the degree, one strict inequality suffices
for a greedy colouring, by colouring in decreasing distance from that
vertex. In a connected uncolourable instance with a cut vertex x, split
the graph into two connected pieces meeting only at x, with no edges
between the pieces away from x. For each piece mark the colours at x that
cannot extend to that piece. At most the degree of x in that piece are
marked, by the strict inequality observation applied with just the marked
colours at x. The two marked sets cover the original list, so they partition
it and both bounds are equalities. Recurse with those two lists at x.

In a resulting piece without a cut vertex, adjacent lists must coincide.
Otherwise colour one endpoint with a colour missing at the other and
delete the coloured vertex. The remainder is connected with slack at the
other endpoint. Thus the piece is regular with a common list. By Brooks
(and the degree-one and degree-two cases), it is a clique or an odd
cycle. Consequently each block D of L, counting bridges as K2, has a
palette of size its internal degree. At any vertex the incident block
palettes are disjoint and their union is its list. In particular all
non-cut vertices in one block have the same neighbours in T.

## Count

Counting the edges between T and L gives

    hq = r|L| − 2e(L) = r + Σ_D [r(|D|−1) − 2e(D)].

Indeed each split at a cut vertex duplicates one vertex and no edges.
A clique of size s contributes (s−1)(r−s). Its size is at most r.
An odd cycle of length m ≥ 5 contributes (r−2)m−r ≥ 4r−10,
larger than every available budget E = hq−r in its row below.

| r | E for h = 1 through r, in order | costs for s = 2 through r−1 | possible positive costs summing to E |
|---|---|---|---|
| 4 | 1, 4, 5, 4 | 2, 2 | 2+2 |
| 5 | 1, 5, 7, 7, 5 | 3, 4, 3 | 3+4 |
| 6 | 1, 6, 9, 10, 9, 6 | 4, 6, 6, 4 | 6 or 4+6 |
| 7 | 1, 7, 11, 13, 13, 11, 7 | 5, 8, 9, 8, 5 | 5+8 |

A zero-cost K_r can meet only bridges, since its internal degree is r−1.
If it meets just one bridge, its r−1 non-cut vertices all see the same
high, so q ≥ r−1.

## The three larger values

For r ≥ 5 there is at most one bridge. A zero-cost block would therefore
be a leaf and require h ≤ 3. At r = 6 or 7 a bridge occurs only for
h = 4 or h ∈ {4,5}, respectively. At r = 5 the only remaining possibility
is h = 3 and a K5 joined by a bridge to a triangle. The four non-cut
vertices of the K5 exhaust one high's four contacts, yet each non-cut
vertex of the triangle needs all three highs. Impossible.

Without a zero-cost block we have one or two cliques. A single clique
of size s has a common set of r+1−s high neighbours, giving K_{r+1}.
For two cliques meeting at a cut vertex, the table gives h < r in every
case. A colour unused on T belongs to every low list, hence to both
block palettes by taking a non-cut vertex of each. This contradicts
disjointness at the cut vertex. This proves the claim for r = 5, 6, 7.

## The four-colour case

Now h = 2 or 4. There are exactly two positive-cost blocks, each a
triangle or a bridge.

* Two triangles must meet at a vertex. The unused-colour argument forces
  h = 4. The two disjoint palettes of size two partition the four colours.
  Thus the two non-cut vertices of each triangle see the complementary
  pair of highs. This is C5[K2] minus a vertex, with the shared vertex
  the singleton.
* One triangle and one bridge with no K4 are impossible. For h = 2 use
  the unused colour. For h = 4 the bridge leaf needs three high neighbours
  and the two non-cut triangle vertices need the same two highs. These
  sets intersect, exceeding q = 2. With a K4 it must be a leaf joined by
  the bridge to the triangle. This requires h = 2, and the high seeing
  three vertices of the K4 also sees both non-cut triangle vertices,
  exceeding q = 4.
* With two bridges, contracting each K4 gives a three-vertex path. For
  h = 2 both ends must be K4s since a leaf vertex would need three highs.
  Their non-cut triples see distinct highs. The middle cannot be a K4,
  since its two non-cut vertices would need the same high, and each high
  has only one contact left. A singleton middle sees both highs. Each
  end K4 forces its attachment vertex to the colour of the high seen by
  its triple, so the middle can use either unused colour.
* For two bridges and h = 4 neither end can be a K4. If the middle is a
  singleton, its two high neighbours are precisely the two distinct
  highs missed by the leaves, by counting two contacts per high.
  Give each leaf its missed colour and the middle either other colour.
  If the middle is a K4, its two non-cut vertices see the same high c,
  using both contacts. Each leaf therefore sees the other three highs.
  This is Γ, with the two leaves playing b1 and b2.

In the two surviving graphs every low sees a high. Such a low cannot have
an extra neighbour in F, since it would then have degree five and would
have to see all four highs, whereas those highs already have full degree
and it sees fewer than four. Hence M is a whole component. Both shapes
really obstruct colouring. In the first the two pairs of triangle vertices
use all four colours between them, leaving none at the centre. In Γ both
leaves are forced to the colour of c, excluding that colour throughout
the low K4.

## Consequence for a least division, including several obstructions

Use §47(b)'s objective with sides A, B and allowances r, s = 8−r.
Call a component an obstruction if it is not colourable with its side's
allowance. Delete **all** obstruction components of A to form A₀.
For any v in B with s neighbours in B, and r = 5, 6, 7, we obtain

    A₀ + v is not r-colourable  iff  v sees a K_r in A₀.

Indeed moving one vertex shows that both own-side bounds hold, since an
excess of one would strictly lower the objective on moving. Moving v
therefore costs 0 or 1. In the first case no neighbour in A can have
own-degree r, since moving v would violate the bound in another minimum.
In the second case the neighbours in A of own-degree r form a clique.
Otherwise after moving v, moving two such nonadjacent neighbours back
saves at least one each. This is §47(c). Thus in A₀ + v the vertices of
degree r+1 form a clique. The claim applies and any K_{r+1} must use v.

For a unique obstruction on B and none on A, every vertex v of that
obstruction satisfies the left side in a BK counterexample, since deleting
v makes B s-colourable. For (7,1) this puts both endpoints of the unique
edge in 8-cliques. The cliques are distinct since each contains only one
B vertex, and disjoint by the repository's `eight_cliques_disjoint`.

With several obstructions the equivalence still holds individually.
It does **not** imply that the left side holds for any one v. Colourings
after separate insertions need not work simultaneously.

## A necessary overlap for simultaneous failure

Suppose A has no obstruction. Choose one vertex from each obstruction
of B, forming an independent set S. Then B − S is s-colourable. In a
counterexample A + S is not r-colourable. Take an inclusion-minimal
R ⊆ S such that A + R fails. A singleton is covered by the equivalence
above. Otherwise let U be the union of the components of A touching at
least two distinct vertices of R.

**Every v in R has at least r neighbours in U.** Indeed U + R is still
uncolourable. Any colouring of it extends over each omitted component
by taking its colouring with its sole contact in R (available by
minimality) and permuting colours to agree at that contact, or just
colouring the component when there is no contact. On the other hand
U + (R − v) is colourable, so greedy extension proves the bound.
In particular at most one A-neighbour of v lies outside U.

For (7,1), if A is K8-free, every choice of endpoints of the matching
in B must therefore contain a subset of at least two endpoints, each
with at least seven neighbours in components shared with others in that
subset. A sufficient test for success is to peel any endpoint with
fewer than seven such neighbours, recomputing shared components after
each deletion. If all peel away, no minimal failure could have survived
the first deletion of one of its members. Finding a choice that peels,
or handling a surviving subset, remains open here. The overlap bound
can be weak when A is connected. This gives no proof of BK.
