# Why a static witness is Ore

A candidate paper proof of [Lemma F](BOOK_SKELETON.md), reorganising
[A353, Chapters IX–XI](../proofs/bk9-candidates/A353-v2.pdf).
The Lean target is [`Static.impossible`](../proofs/bk9-core/Proof/StaticColour.lean).
This version has not been formalised.

**Theorem.** Let M be 5-critical with maximum degree at most five. Call
vertices of degree five high and the others low. Suppose some disjoint
cliques of order at most four, called groups, cover the highs and contain
every edge between highs. Each low has at most two high neighbours outside
its group, counting all for an ungrouped low. No outside vertex sees two
members of a group of order four. Then M is 5-Ore.

The idea is to measure a failed colouring twice. A low cycle which refuses
to extend a colouring forces its external neighbours to use just two colours.
One or two extra edges then produce a smaller critical graph. Its density
bounds how many edges can leave it, while permuting the four colours on
the other side bounds the same cut from below. The useful currency is a transposition.
**One crossing edge can block only one swap of colours.**

## 1. Four units

Take a smallest counterexample and discard groups without highs. Write H,L
for the highs and lows, U for the ungrouped lows, and call a group of
order four a *four*. Give a high in a group of size m charge 4 − m,
and a low with r outside high neighbours charge 2 − r. A high has two
exterior edges plus its charge, all going to lows. Hence by counting and
Kostochka–Yancey (Lemma E),

    total charge = 2(|L| − |H|) = 2p(M) ≤ 4,     p(G) = 9|V(G)| − 4|E(G)|.

All charges are nonnegative. Let s count highs in triples, t highs in
smaller groups and D lows in fours. Then s + 2t + D ≤ 4 and s + t + D
is even by parity of |H|.

**No two highs see an entire low triangle.** Otherwise they are nonadjacent
(a K₅ is impossible). Delete the triangle and identify the two tips. This
is the usual inverse Ore operation. In any four-colouring of the
original graph the tips would have to agree. A colouring of the reduced
graph would conversely give equal colours to the tips and extend over
the triangle. Deleting any remaining
edge makes it colourable by criticality, since the intact triangle forces
agreement. The merged vertex must have four distinct neighbours by minimum
degree (a colouring with it deleted exists by criticality). Thus it is low
and p is unchanged.

Neither tip belongs to a four. A four containing a tip and a triangle
vertex would have to contain the entire triangle by single contact, and
the other tip would see three members. A four containing just the tip
would require six neighbours at it. If their group sizes are m,n and
contain a,b highs, then a(4 − m) + b(4 − n) ≤ 4. Hence the new low sees
at most a + b − 2 ≤ 2 highs. Keep the surviving parts of groups containing
highs. A surviving low gains no exterior high neighbour, even if its
group disappears, since then all its former high mates have gone. The only possible new double contact with a four is through two
of its lows, one at each tip. Their charges force both tips to be sole
highs of triples, each with two low mates. To reach a low of the four
each tip must have at least one mate on the deleted triangle, since only
one of its five places is left after the triangle and the four. Its other
mate is then on the triangle too, because the first mate already has
its four neighbours there and at the tips. That requires four vertices
on a triangle. This proves the assertion by minimality.

## 2. What a cycle forces

Let C be a component of M[L] which is a cycle contained in U. Give M − C
any four-colouring. Each row (vertex of C) sees two highs. Their colours
must be distinct and the same unordered pair at every row, and C must be
odd. Indeed a repeated colour gives slack, unequal adjacent two-lists
allow one to start with a colour missing at the last vertex, and an even
cycle with constant lists alternates.

We use one elementary property of 5-Ore graphs, proved at the end.
With maximum degree five, each K₄ has either an outside vertex seeing
three members or two outside vertices seeing disjoint pairs. With one
unit of excess above degree five, some outside vertex still sees two.

**Cut identity.** Add j edges between contacts of C in M − C and take
a 5-critical subgraph N needing all the additions. Let S be its vertices,
k the size of their edge cut in M, i the part internal to groups, W the
charge on S and o the number of old edges inside S omitted from N.
Every old low retained keeps its whole star. Hence all cut edges leave
highs. Counting exterior high–low edges as before gives
2(l − h) = W − k + i for the old low and high counts in S. Since
p(N) = l − h + 2k + 4o − 4j,

    3k + i + W + 8o = 2p(N) + 8j.                         (1)

Here k ≥ 4, as every 5-critical graph is 4-edge-connected (permute the
colours on one side of a smaller cut).

**One edge.** Any two distinct high contacts can be made different in
some colouring off C. Otherwise add the edge between them. By (1),
k ≤ 6 and o = 0. Each endpoint has lost an edge to C, so Δ(N) ≤ 5.

If N is not Ore, (1) forces k = 4 and i = W = 0. Thus S consists of
whole high fours and ungrouped lows inducing cycles (the latter have two
high neighbours and keep both low neighbours). Request three
distinct high positions at each such cycle, disjointly. Hall applies
since each offers six or more incidences and a high supplies at most two.
Make a bipartite multigraph with one left vertex per four and one edge
per high ending at its request or a private right leaf. A four-edge-colouring
makes every four rainbow and every cycle extend. To respect the added
edge give one endpoint colour one and avoid that colour on the other.
Match the remaining left vertices avoiding the occupied right vertex
and the forbidden edge. Any r of them retain at least 4r − 3 edges
against right degree three, more than 3(r − 1). Finish by König.

If N is Ore, no whole four occurs, since just one new edge cannot give
the required outside contacts. A partial four would retain only highs,
each losing at most one mate (the endpoints already lose an edge to C).
Thus three highs lose a mate, giving i ≥ 3 and k ≥ 5. Equation (1)
leaves no charge for any other high or partial four, yet the two endpoints
are in different groups. Consequently h ≤ W ≤ 4. For k = 6 there is no
charge, and for k = 5 we have h ≤ 3 and |N| = 2h − 1 ≤ 5. A K₅ with
three old highs is impossible since the third already joined both endpoints.

For k = 4, |N| = 2h + 1 is five or nine by the order of an Ore graph.
Five gives the forbidden common low triangle. At nine, h = W = 4 and
i = 2. All four old highs in S belong to triples and exhaust the budget.
The five old lows have maximum low degree two. The nine-vertex Ore graph
of maximum degree five is the balanced composition of two K₅'s, with its
lows inducing K₄ and K₃. Thus the five old lows induce a triangle and an
edge. The edge is exactly the two low mates of a sole high in a triple,
since ungrouped lows keep both low neighbours and a low with two high
mates is isolated among lows. No sole high can lose both mates. So the
other three highs must form one triple. Both triples are intact, contrary
to i = 2.

**Two edges.** It follows that distinct row pairs are disjoint with no
edge between them. A shared member or a cross edge would force equality
of two distinct contacts. In particular each four contributes at most
one position. There are at least two pairs. A constant pair on a
triangle was excluded in §1. On a longer odd cycle the two highs would
use all five edges on U and hence be singletons, costing six units.

Take x in a least frequent pair and y,z in a most frequent pair,
breaking ties so the pairs differ. Add xy,xz. These forbid all colourings, and the
one-edge result shows both are needed. Equation (1) gives k ≤ 8.

At k = 8, N is Ore and i + W = 2. No four is cut. A whole four of
highs is impossible. Even after the additions no outside vertex sees
two members, since each four supplies at most one contact and exterior
highs originally miss all its highs. Only x can have degree six, so
the Ore property applies. Now **each of x,y,z costs a separate unit**.
Outside fours charge the high itself. Inside a four charge one of its
lows, available because no pure high four occurs. This contradicts W ≤ 2.

Put T = V(M) ∖ (S ∪ C). Suppose T is nonempty. Let c count edges from
S to C. There are at most 7 − c links from S to T. Fix a colouring off
C and swap two colours throughout T. Each link blocks only the swap of
its endpoint colours. But every legal swap must keep the palette of y,z
at every row. A contact in T with mate in S must keep its colour, ruling
out **three** swaps. A whole pair in T must keep its palette, ruling out
**four**. Fixing both colours individually rules out **five**.

* If c ≥ 5, T touches C by 4-edge-connectivity. Two links cannot
  block even three swaps.
* Otherwise all pairs occur once, since a repeated most frequent pair
  gives c ≥ 5. If c = 4, there are at most three links. A whole pair
  in T suffices. Without one at least two contacts in T have fixed mates
  in S. Start with these contacts differently coloured by the one-edge
  result, so five swaps must be blocked.
* If c = 3, T contains the mate of x and a whole pair. Fixing one
  colour and preserving the palette fixes both. Four links cannot
  block five swaps.

Thus T is empty, k = 2|C| ≤ 7, so C is a triangle. Deleting it removes
nine edges and adding two back gives p(N) = p(M) + 1 + 4o. For p(M) = 2
this is neither five nor at most two. We have proved

> **At p(M) = 2 there is no cycle component of M[L] contained in U.**
> At smaller potential every such component is a triangle, and each
> four supplies at most one high to it.

## 3. At most two units of charge

Here t = 0 by parity and s + D is zero or two. A *copy* means giving
a high the colour of an exterior high at one of its low mates. This
creates slack at that low. One slack vertex suffices for its whole low
component, by colouring towards it.

If s + D = 0 all groups are high fours. The low graph has minimum degree
two and total excess over two at most two. It is a Gallai forest by the
degree-list theorem. Besides cycles there can be just two odd cycles
meeting at one vertex or joined by a path. Indeed a K₄ block costs four
and otherwise a component with b cycles costs 2(b − 1).

Request three positions per cycle component as in §2. For a leaf cycle
of length at least five do the same on its noncut vertices. For a leaf
triangle with a degree-three cut vertex, include that vertex's one contact
in the request. These work by the bad-list form of the degree-list theorem.
On a bad component every cycle block has a fixed two-colour palette
contained in the lists at all its vertices, with disjoint palettes at
shared vertices. At least five incidences suffice for one extra triple,
by rounding in Hall's count.

For two triangles meeting at a vertex ask instead for equal colours on
one noncut contact from each. This prevents their forbidden pairs
from being complementary. Each side offers four incidences, at most two
per group. Partition the groups so each class supplies two on the first
side. Take a class supplying at least two on the second side and the
opposite class on the first. Request one position from each, disjointly
with the cycle triples by Hall. Make the two private edges colour one
(they are in different groups), match the remaining left vertices in
colour one by Hall and finish by König.

Now s + D = 2. All charge is spent. Each grouped low sees only highs
externally and M[U] consists of cycles. Request three positions per
cycle and **one input per triple** from the outside highs at its low
mates. A triple with j highs offers 2(3 − j) incidences for its input.
To realise the copy, give the triple a left and a right vertex joined by
4 − j parallel edges. Its j highs are outputs at the left and the input
ends at the right. König forces the input colour onto an output.

* If D = 2, call a high feeding a grouped low special. On each cycle
  offering a special take one (it reaches at most one cycle), and use
  ordinary highs for the rest. Four ordinary offers remain for the two
  slots there, six elsewhere. Append each grouped low to the right
  vertex of its special high, using a private vertex for an unused high.
  Right degrees are at most four.
* If D = 1, exclude the high feeding the low of the four as a triple input, leaving at least
  two of four offers. Only the high of the triple can supply a third
  incidence anywhere. Hall still holds by rounding. Append the grouped
  low of the four as above.
* If D = 0, only the two highs in triples can supply a third incidence.
  If Hall holds, König finishes directly. Otherwise a deficient collection therefore lacks just one position, uses both
  third incidences and has exactly two offers per slot. It cannot include
  the four-offer input of a one-high triple. A two-high triple gets no
  input from itself. So both highs send all their exterior edges to
  cycles. Each reaches at least two cycles by §2 (three occurrences on
  one triangle would have a constant partner).

  Allow one of these highs to serve two distinct cycles. This repairs
  every deficient collection by capacitated Hall. Indeed the cut test
  counts each position once if present, and the doubled one twice if
  present on two cycles. For one-high triples simply identify the output
  with its chosen input on a four, since both inputs come from fours.
  For a two-high triple keep the parallel edges. Give the doubled position
  colour one, occupying its left vertex once and both right vertices.
  For r other left vertices at least 4r − 4 edges remain against right
  degree three, enough for r ≥ 2. A single remaining vertex is a four.
  At most one of its original positions touches each occupied cycle by
  §2, and at most one other position serves through a copied output.
  So Hall completes colour one. Three more colours finish by König.

## 4. Four units of charge

There is no component of the low graph entirely in U with every vertex
of degree two. We shall use this by marking just the lows in groups.

**A group of order at most two.** If t = 2 the groups involved have
order two. All low degrees are two except for the low mates of these
highs, of degree one. Thus there must be two mates and one path.
Copy at one end.

If t = 1, then s + D = 1. A singleton would spend the full budget with
the other triple or grouped low, leaving U a union of cycles and nonempty
by |L| = |H| + 2. So there is a high x with one low mate v. Just one
charge remains. Every component contained in U would have even excess
at most one, so there is none. The low v has an outside high to copy.
If there is a one-high triple its two low mates together have at least
three outside contacts to copy from. These two copying instructions
can always be met. Follow the choices until they reach a four, or give
a mutual pair any common colour.

If instead there is a low w in a four, it is either isolated among lows
or in the component of v (a separate component with just w and degree-two
vertices cannot have w of degree one). In the isolated case make its
fourth colour differ from its exterior high. This is one inequality
between positions in different fours after the copy, or automatic if
x copies from w's own four and w sees x.

**No small group, s + D = 4.** There are no ungrouped lows, since all
would lie on cycle components. With n fours and g triples, counting
lows minus highs gives 4n = 6 − 4s + 3g. Thus g = 2 and n = 3 − s.
Since s ≥ g and n = 0 would force D = 0 and s = 4, we have
n = 1, s = D = 2. Give both triple highs the
same colour and use it also on a high of the four. The two lows of
the four avoid this colour as required. Each remaining low sees at most
one high of the four, so the two mate pairs have lists of size at least
two and extend.

**No small group, s + D = 0.** The lows have minimum degree two and
excess four. A K₄ block consumes it all and is a whole component. Give
two of its high contacts different colours, possible since each high has
only two contacts. Otherwise there are at most two components, each with
at least four degree-two rows from two leaf cycles. Equate the high
neighbours on one row per component. For the second avoid both positions
of the first, each having at most one further incidence. The two pairs
can take colours one and two since each crosses groups.

**No small group, s + D = 2.** First take D = 2. Colour the fours as
units. Write z for the number of grouped lows without an exterior high,
and δ for the sum of charges on U. Then z + δ = 2. The graph M[U] is
nonempty since |U| = 4n − 2. It is connected and has a row with two
high contacts. Indeed in each component the sum of charges plus the
number of edges to grouped lows is even by degree counting, and cannot
be zero by §2. If δ = 2 it contains two cycles and hence four noncut
degree-two rows on leaf cycles. If δ ≤ 1 at most one row misses a high
contact. Equate the two highs on such a full row. Complete each four
independently and uniformly. Each of at most two edges between groups
has an unprescribed low end with at least three equiprobable colours,
so the sum of conflict probabilities is at most 2/3.

In the remaining cases assign base low degree two to U, one to each
member of a pair of low mates in a triple and zero to the other grouped
lows. The two remaining charges are exactly the excesses above these
bases. Each component has even excess since mates stay together. Thus
there is one component E of excess two. All others are isolated grouped
lows or isolated mate pairs, by §2.

* For a triple with two highs and low v, if v has one exterior high,
  copy it to finish E. If it has none, E is a cycle. Its other rows
  cannot all see both triple highs, since at most three such rows fit,
  and an odd cycle would then be a triangle forming a K₅ with the highs.
  Equate a row's contacts from different groups. If v is isolated, E
  has two cycles and at least four degree-two rows. Again some row
  misses at least one triple high. Equate its contacts, then include
  a colour from v's two exterior highs on the triple, possible since
  at most one internal high is prescribed.
* Otherwise there are one or two one-high triples. Each mate pair has
  at least two exterior high contacts. If E contains a pair, satisfy
  all pairs by copying, following choices as before. Otherwise E has
  a degree-two row in U. It has two cycles if entirely in U, or is a
  path from the sole grouped low of a four into a cycle. Equate the
  contacts on such a row. When there are two triple highs, choose a
  row using at most one of them, possible since four rows are available
  and each triple high has only three exterior edges.

  If this prescribes the colour of a triple high x equal to a high
  of a four Q, have x copy a supplier outside Q. Indeed its isolated
  pair offers four contacts, at most two from Q. If the supplier is
  the other triple high, that high in turn can copy x or a supplier
  outside Q for the same reason. This prescribes at most one high per
  four in the common colour. Unconstrained triples now copy freely.
  With one grouped low w in a four, if isolated it must avoid its exterior
  high. This is automatic if that high is prescribed in the common
  colour and w's group has a high of that colour. Otherwise permute
  the remaining colours there to avoid the conflict (a triple copying
  from that same four already avoids w).

All cases give a four-colouring, a contradiction. ∎

## Appendix. The Ore observation

For a 5-Ore graph put b = Σ max(0,d − 5). Prove the following by induction
for a four-clique Q. Exclude K₅, which has all four contacts at one vertex.

* If b = 0, an exterior vertex of degree at least five sees at least
  three members, or two such vertices see disjoint pairs.
* If b = 1, an exterior vertex of degree at least five sees at least
  two members, or a low sees at least three.

In the last composition let a,d be the old degrees at the deleted edge,
and c the degree of the split vertex, partitioned into parts r,t.
The two new degrees are a − 1 + r and d − 1 + t. Their contribution
to b is at least a + d + c − 12. Subtracting the old contributions
shows that the increase over the sum of the children's budgets is at
least the number of a,d,c above four. Zero increase therefore means
three lows and a balanced split, creating two degree-five tips.

The clique projects to one child. It cannot meet both interiors or use
both tips. To project through the split vertex requires a part of size
at least three. If the child is K₅, deleting an edge leaves its exterior
vertex seeing three. Splitting the exterior vertex gives disjoint pairs
in the balanced case, and otherwise the larger part sees three. Splitting
inside Q leaves the fifth vertex seeing at least three and costs a unit.

Otherwise, at zero increase all high witnesses persist. A low witness
seeing three either persists, becomes high losing at most one contact,
or splits into highs one of which keeps two. At positive increase the
child has budget zero. Deleting an edge or splitting within Q spoils
at most one contact, hence at most one of two disjoint pairs. Splitting
an exterior witness leaves the other witness intact if there were two,
or puts at least two of three contacts at a new tip of degree at least
five. This proves the observation.

## Lemma G in three paragraphs

**Proposition.** A 5-critical 5-Ore graph of maximum degree at most five
arises from K₅ by low splits if every induced four-cycle of highs meets
a K₄. This includes disjoint cliques of highs. It also covers
[`HighLabels`](../proofs/bk9-core/Proof/HighSquares.lean), where the highs
outside the protected fours induce disjoint cliques. No bound on the
number of high neighbours of a low is needed here.

Call a triangle of lows with two common nonadjacent high neighbours a
*terminal triangle*. Every four-clique meeting these five vertices consists
of the triangle and one tip. Indeed a triangle vertex has no other
neighbours and a tip has only two neighbours outside the triangle. In particular contracting the triangle
as in §1 preserves the four-cycle hypothesis. The surviving highs induce
the same graph, and any K₄ meeting them survives.

To find a terminal triangle unless the graph is K₅, induct on the
edge-deletion child of the last Ore composition. Both children have
budget zero, and both endpoints of the deleted edge were low. Thus any
induced high four-cycle of this child persists in the parent, and a
K₄ meeting it lies on the edge side, so the hypothesis descends.
If the child is K₅, its three untouched vertices give the triangle.
Otherwise take its terminal triangle. If the deleted edge touches that
triangle, both endpoints lie on it, since its only outside neighbours
are high. The two endpoints now become highs and form an induced
four-cycle with the two old tips. No K₄ meets this cycle. Such a K₄
would lie on the edge side (a tip has only two neighbours on the split
side), and in the child it would have had to contain the whole triangle,
hence the deleted edge. This contradiction shows the triangle survives.

Contract the triangle. The result is critical of the same potential
five, hence Ore by Lemma E. Iterating gives the construction, since
reversing each contraction splits four neighbours two and two.

This proves the graph conclusion of [`FiveOreOn.low_split`](../proofs/bk9-core/Proof/LowSplit.lean).
The partition argument still has to supply the protected labels and pass
from the static reduction to the original witness. See
[`InactiveOre.lean`](../proofs/bk9-core/Proof/InactiveOre.lean).

## Checks

[Local arithmetic checks](../research/check_static_short.py) cover the
cut budgets, the orders of the one-edge Ore projections, the transposition
counts and the group profiles. The arguments above do not depend on the
checks. [Three contacts](THREE_CONTACTS.md) gives a different direct
colouring proof in the cases with no low in a group smaller than four.
