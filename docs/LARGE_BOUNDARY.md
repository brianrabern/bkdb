# Excluding orders 17 and 18 when b ≥ 6

**Status — argued.** This note has not been checked in Lean.

This is a paper argument continuing [Exchange boundary](EXCHANGE_BOUNDARY.md).
It applies only with the extra structure of the division, not to arbitrary
8-critical graphs of maximum degree eight. No enumeration of graphs is used.

## Setup

Suppose an induced witness M has order n in {17,18}. Use the notation
of [Several blocks](SEVERAL_BLOCKS.md). The graph M has no K8, is not
7-colourable, and is vertex-minimal with this property. It has h vertices
of degree eight and the rest have degree seven. The set H of degree-eight
vertices **of F** consists of the h highs of M and b lows of M.
Write m=h+b, R=V(M)−H and t=n−m. No three vertices in H are independent.
The inequalities b≥6, m≤14, 5n≤7h+40 and n≡h modulo two give the
three rows below.

Let J be the complement of M[H]. It is triangle-free. Each vertex of
R has at least 8−t neighbours in H, so

    2e(J) ≥ m(m−1) − 7m − h + t(8−t).

| n | h | b | m | t | lower bound on e(J) |
|---|---|---|---|---|---|
| 17 | 7 | 6 | 13 | 4 | 37 |
| 17 | 7 | 7 | 14 | 3 | 46 |
| 18 | 8 | 6 | 14 | 4 | 46 |

## If J is not bipartite

Take a shortest odd cycle of length q. It is induced and q≥5. Each
outside vertex has at most two neighbours on it, since three or more
would give an odd gap between successive neighbours of length at most
q−4, producing a shorter odd cycle. Thus

    e(J) ≤ q + 2(m−q) + floor((m−q)²/4).

The last term is the triangle-free bound. Indeed in a triangle-free
graph on p vertices, the ends of each edge have degree sum at most p.
Summing and using Cauchy gives 4e²/p ≤ Σ d² ≤ pe. For even p, equality
at p²/4 means regularity of degree p/2, and the neighbourhoods of the
ends of an edge give the two independent parts of a complete bipartite graph.

The upper bound decreases with q and is at most 43 for m=14, impossible.
For m=13 equality is necessary, with q=5. Hence R is a K4, the eight
vertices off the cycle in J induce K_{4,4}, and each has two neighbours
on the cycle.

J has a matching covering all but any prescribed vertex v. For v on
the cycle, use the remaining four cycle vertices and the K_{4,4}.
For v off the cycle, match a vertex in the opposite part to the cycle,
then use the remaining K_{3,3} and four cycle vertices. This gives a
7-colouring of M[H] with v alone in its colour.

In any such colouring, each vertex of R has exactly four neighbours
in H, so its list has size at least three. By Hall the colouring
extends to the K4 unless all four lists are identical triples. Taking
v to be any vertex of H meeting R, its singleton colour must therefore
be forbidden at every vertex of R. Thus each vertex of H meeting R
sees all four members. There must be four such vertices, each of degree
at most four in M[H] and hence at least eight in J. But every off-cycle
vertex has degree six in J, and the five cycle degrees sum to 26.
Four degrees of eight are impossible.

## If J is bipartite

Its parts are cliques A and B of M, of orders 7 and 6 or 7 and 7.
Choose A of order seven containing a low of M. With two sevens one
of them certainly does. In the 7+6 case h=7, and if all seven highs
formed A the [high-clique lemma](CLIQUE_HIGHS.md) would colour M.

Colour M−A with seven colours. Each vertex of A has at most two
neighbours outside A, so its list has size at least five. A Hall
obstruction on six vertices would require six vertices each missing
the same two colours. This needs six highs in A. When the two parts
both have size seven, choose A with at most four highs, which avoids
this. In the 7+6 case we will separately exclude the six-high possibility
below. A Hall obstruction on seven vertices requires some colour
seen by every vertex of A.

Fix a low in A, let x be its unique neighbour outside A and c the
colour of x. Write p(u)=|N(u)∩A|. To avoid the seven-vertex obstruction
it suffices that some vertex of A misses c. We first arrange this.
A vertex u of R has at least p(u) choices when recoloured alone in
M−A, since its degree in M is seven.

* If x lies in B, or x lies in R with p(x)=1, recolour all vertices
  of R with p≥2 away from c, one at a time. At most one member of B
  has colour c and it sees at most three members of A. The remaining
  c-contacts cover at most four more. Equality at seven would require
  |B|=6 and four independent vertices of R each seeing one member
  of A. Each must then see all six members of B to have degree seven,
  giving those six degree at least nine, impossible.
* If x lies in R with p(x)≥2, the six-vertex obstruction would already
  imply the seven-vertex one, since some high of A also sees x if
  there are six highs. Try each of the at least p(x) colours available
  at x in the original colouring. For each trial recolour the other
  vertices of R with p≥2 away from the trial colour. These trials
  keep B and the vertices with p≤1 fixed. If p(x)≥3, some vertex of
  A misses x (otherwise K8), and its at most two outside contacts
  cannot supply all the trial colours. If p(x)=2, the other five
  vertices of A would have to receive both trial colours. The two
  corresponding vertices of B supply at most six incidences in total
  (an absent colour supplies none), and the other three vertices of
  R with p≤1 supply at most three. This is fewer than ten.

It remains to check that an obstruction on six vertices alone can be
broken. Here |B|=6, A has six highs, and x sees only the one low in A.
The twelve contacts of the six highs must all use a single pair of
colours avoiding c. There are at most 42−37=5 edges from A to B.
If some u in R has 3≤p(u)≤5, recolour u to a colour different from both
its current colour and c. This breaks the common missing pair (the
other outside neighbour of an affected high retains its colour and
some high is unaffected), and cannot restore the obstruction at c.
If all p(u) for u in R are at most two, the thirteen contacts
of A require exactly five edges to B and all four vertices of R with
p=2. Equality e(J)=37 then forces R to be a clique by the degree count
in the setup. Its four vertices cannot all use the single pair of
colours.

Finally suppose u in R sees all six highs of A. It misses the low v
of A. Delete A and u to obtain L. Each of the six highs has exactly
one remaining neighbour in L. Let W be the set of these neighbours.
In every 7-colouring of L they must all have the same colour. Otherwise
give u and v the same colour avoiding their at most two remaining
neighbours' colours. Each high now has at least five choices among the
six other colours and the union has size six, so Hall finishes.
The set W cannot be a singleton, since the six highs would then have
no edges to the rest of M except through u,v and that single vertex.
Indeed that vertex has only six neighbours in the clique and could
have up to two others, giving a cut of size at most four around
A together with u and the single vertex, against 7-edge-connectivity.

Join any two members of W. Degrees do not exceed the original degrees
in M, so at most one vertex of the resulting graph has degree eight.
The high-clique lemma forces a K8 using the new edge. Thus each pair
has six common neighbours in L. Every low in W has exactly six
neighbours there and so takes only one contact from the six highs.
The possible high in W takes at most two. Hence at least four lows
in W share the same neighbourhood of six vertices forming a clique,
giving degree at least nine there. This finishes the bipartite case.

**Conclusion.** Neither order is possible. Under the hypotheses of
Exchange boundary, the extremal witness has order at most sixteen.
This statement uses the independent-set bound on H from the division.
It does not settle the unrestricted order-17 or order-18 searches.
