# Excluding three participating vertices by a cut

**Status — argued.** This note has not been checked in Lean.

This continues [Several blocks, §§6–8](SEVERAL_BLOCKS.md). Paper proof,
not Lean. The cut argument is independent of the exchange construction.

## Result and scope

Let G be a **minimum-order counterexample** to 8-colourability among
graphs of maximum degree at most nine with no K9. Suppose G has no K8.
The same result holds if G is minimum-order just among K8-free
counterexamples of maximum degree at most nine, by the extra argument
below. We use minimality on smaller graphs with an added edge. Merely
assuming that proper induced subgraphs of G are colourable would not
justify that step.

For |G|>30 the small-boundary extremum of §7 is **impossible**.
In the gap-two case the extremal witness must have b≥3 and n≤23.

## Application first

Use the initial witness M, initial independent side I and set Z of
initial I-vertices ever entering M. Write n=|M| and let h count vertices
of degree eight in M. If |Z|≥3, choose **any three** of them, T.
Each has all nine neighbours in M by §7. They are independent. Put
U=V(M)∪T. The degree sum inside M is 7n+h, so

    e_G(U,V−U) ≤ 9n − (7n+h) − 3·9 = 2n−h−27 ≤ 11.

Indeed §6 gives 5n≤7h+40 and n≤26. Thus 2n−h≤(9n+40)/7≤274/7.
For the sharp integer bound use parity: at n=26 we need h≥13 and
h even, so h≥14. At n≤25 the displayed fraction is already below 38.
Hence 2n−h≤38. As |U|≤29 and |G|≥31 both sides have at least two
vertices. This contradicts the cut lemma below.

Only the three neighbourhood containments and the numerical witness
bounds are needed. There is no need to classify the exchange graph
on the moving vertices or even to assume h≥10 for this step.

**Two participating vertices finish the small-boundary case.**
By the high-clique lemma M has a nonadjacent pair of degree-eight
vertices. By §§3 and 7 they have distinct neighbours in I and each
can be exchanged, so |Z|≥2. We just showed |Z|≤2. If h≥10, §8
excludes equality. If h≤9, then 5n≤7h+40 and n≡h modulo two give
n≤19 (at h=9, n≤20 and n is odd). Now

    2n−h ≤ (9n+40)/7 ≤ 211/7.

To obtain the needed bound of 29, note that n≤18 gives at most
202/7, and n=19 requires h≥8 and odd, hence h=9. Applying the
same cut count to M∪Z gives at most 29−18=11 edges, again impossible.

## Cut lemma

Every edge cut in G with at least two vertices on both sides has at
least twelve edges.

Suppose otherwise. Choose such a cut (A,B) of minimum size d≤11.
Minimum degree is at least eight by greedy extension. A side of order
two would already send at least fourteen edges across. Thus each side
has order at least three. No vertex sends five or more edges across,
since moving it would reduce d by at least one and leave both sides
of order at least two.

Colour A and B separately with eight colours. Make an 8 by 8 table,
marking a cell (i,j) if some cut edge has colours i on A and j on B.
A perfect matching of unmarked cells would permute the palettes to
colour G. By Hall's theorem some k rows have at most k−1 available
columns, so a rectangle of k by 9−k cells is marked. For 2≤k≤7 this
requires at least fourteen marks. Therefore a full row or a full
column is marked.

Interchange A and B if needed so all eight A-colours occur at the cut.
Fix this colouring of A only. At least 16−d≥5 of its colours occur on
exactly one cut edge each, counting edges with multiplicity. In
**every** 8-colouring of B a full column is marked, because a row
cannot contain eight marks when the other seven rows each have at
least one. Thus the B-ends of all the single-occurrence edges must
have the same colour in every colouring of B.

In the minimum-order BK setting these B-ends are one vertex. Indeed
if two of them were distinct, they would be nonadjacent. Join them
in G[B]. Both had a cut edge, so degrees stay at most nine. A new
K9 would contain an old K8 after omitting one end of the new edge.
This is impossible. Minimality colours this smaller graph, separating
the two ends. Consequently one vertex sends at least five edges across
the minimum cut, a contradiction.

## If minimality is only among K8-free graphs

Here adding an edge could create K8. We give the replacement for the
last paragraph. All degrees and deficits in this section refer to the
specified induced subgraph L, not the whole graph.

**Claim.** In a proper induced subgraph L of G, let S be at least two
vertices of degree at most eight that always get the same colour in
every 8-colouring of L. Then

    Σ_{v∈S} (9−d_L(v)) ≤ 4.

Every member has degree at least seven, since otherwise one could
recolour it alone. The members are independent. Every pair has a
common K6 in L, since adding their edge must create K8 by minimality.

If |S|≥3 there is a single K6 common to all of S. To see this, take
u,v,w in S and choose common six-cliques Q for u,v and R for u,w.
They both lie in the at most eight neighbours of u. Each vertex of
their intersection sees the rest of their union and u,v,w, so
|Q∪R|≤7. If the cliques differ, their five shared vertices have all
nine neighbours accounted for. A common six-clique for v,w must
contain one of those five, since v has at most eight neighbours.
The six-clique therefore lies in Q∪R, by saturation and independence
of S. It contains at least one of the two unshared vertices, giving
either Q or R as a common clique for the triple. Once we have a
clique Q for three members, a six-clique for u and a fourth must
intersect Q. An intersection vertex sees the other vertices of the
union and four members of S, forcing the union to have size six.
This propagates to all members. Degree nine allows at most four.

Four members are impossible. Delete them and Q, colour the remainder,
and give the four independent vertices two colours, using both.
Each loses at most two colours to the remainder, so a common pair
can be chosen by pairing the vertices and taking a different colour
for each pair from the intersection of its two lists. The six vertices
of Q have no other neighbours and can use the remaining six colours.

Thus if the claimed sum exceeds four there must be three members,
at least two of degree seven. Let Q be their common six-clique. Each
member of Q has at most one neighbour in L outside Q∪S. In any colouring
of the remainder the three vertices of S each have at least six
available colours. If we use two colours on them, the six remaining
colours suffice for Q unless all six vertices of Q lose the same one
of those six colours to the remainder. This is Hall's theorem for six
lists of size at least five.

Consequently all six vertices of Q must have a neighbour in the
remainder and those neighbours must have one common colour c in every
colouring of the remainder. Further, c must be forbidden at each
member of S. Otherwise give it to a member allowing it and give the
other two a different common available colour. This would extend and
separate S. Each of the two degree-seven members therefore has its
unique remaining neighbour coloured c as well.

These eight incidences give a set of vertices forced equal in the
remainder, with sum of deficits at least eight. There are at least
two distinct vertices, since a single one would complete Q together
with a member of S to a K8 in L. Each has degree at most eight in
the remainder. The preceding argument, valid for every proper induced
subgraph, already bounded such a set by three vertices of deficit at
most two each. This contradiction proves the claim.

Apply the claim with L=G[B] and S the distinct B-ends of the
single-occurrence edges. If there are at least two, their sum of
deficits is at least five, impossible. One end alone contradicts
minimality of the cut as before.

## Remaining scope

For the gap-two K8-free branch with |G|>30, the only remaining
alternative from §8 at this step is b≥3 with n≤23. The
[next argument](EXCHANGE_BOUNDARY.md) strengthens this. Here b measures
the boundary in F, not the cut of U in G. Larger gaps, smaller orders,
and the branch with 8-cliques are not settled by this argument.
