# Several blocks and the cost of an independent side

**Status — argued.** This note has not been checked in Lean.

**Current argument:** [Gap two](GAP_TWO.md) gives a proposed proof
without an order restriction. The following is the earlier route.

**Update.** In the gap-two case for minimum-order K8-free
counterexamples of order greater than 30, the following paper arguments
reduce the extremal witness to order at most sixteen.

1. [The cut argument](THREE_PARTICIPANTS.md) excludes both small-boundary
   alternatives of §8. It uses minimality for smaller graphs with an added edge.
2. [The exchange argument](EXCHANGE_BOUNDARY.md) extends the exclusion
   through five boundary edges and gives order at most eighteen.
3. [The large-boundary argument](LARGE_BOUNDARY.md) excludes 17 and 18.

Paper argument following [§47](https://github.com/brianrabern/bkdb/blob/main/docs/TOWARD_BK9.md)
and [the high-clique lemma](CLIQUE_HIGHS.md). Not checked in Lean.
Graphs are finite and simple. The main application is the K8-free branch
of BK at maximum degree nine.

## 1. The cost of several insertions

For r+s=8 let f(A,B)=e(A)−r|A|+e(B)−s|B|, and write f* for its minimum.
Here e(A) counts induced edges. Start at a minimum. Each vertex has at
most its allowance of neighbours on its side, by moving that vertex.

Choose an independent set S in B of vertices of own-degree s. For
instance take one vertex from each of several obstruction components.
Put F=A∪S and I=B−S, using the same letters for induced graphs.
By independence the cost increase is

    g = f(F,I)−f* = Σ_{v∈S} (d_G(v)−8).

Each summand is 0 or 1. In fact the following bound works for any
division (F,I) of gap g. For every independent X in F,

    Σ_{x∈X} [2(d_F(x)−r) + 8−d_G(x)] ≤ g.                (1)

The left side is exactly the saving on moving X to I, regardless of
whether the resulting sides are colourable. Thus vertices above degree r
in F have independence number at most g. At gap at most two the maximum
degree is at most r+1, since degree r+2 alone saves at least three.

For r=5,6,7, if g≤1 the high-clique lemma gives r-colourability unless
F contains K_{r+1}. This allows **arbitrarily many** zero-cost insertions.
It applies also if we first delete obstruction components from A when
testing colourability, by restriction of the degree and clique bounds.

For example in the (7,1) division B is a matching plus isolated vertices.
Call an edge expensive if both endpoints have degree nine in G. Select
a cheaper endpoint of each edge. The remaining I is independent and
g is exactly the number of expensive edges. Thus in a K8-free counterexample
**every** minimum division has at least two expensive edges. No assumption
on the total number of matching edges is needed.

## 2. A formulation independent of a starting division

From now on r=7 and s=1. Write w(v)=d_G(v)−6 and w(U)=Σ_{v∈U} w(v).
Expanding f gives

    f(V−B,B) = e(G)−7|V| − w(B) + 2e(B).
    P = max_{B⊆V} [w(B)−2e(B)],    W = max_{I independent} w(I).

For an independent I the gap is P−w(I). In particular the smallest
possible gap is P−W, at most the number of expensive edges above.
For K8-free G with Δ≤9 and χ>8 we have P−W≥2 by (1).

The next results assume such a G and an independent I with gap two.
Thus I has maximum weight. Put F=G−I and H={x : d_F(x)=8}.
Then Δ(F)≤8 and α(F[H])≤2. Since F is not 7-colourable, the high-clique
lemma gives equality in the independence bound.

## 3. Every independent pair of highs can be exchanged

Let x,y be nonadjacent in H. Equality in (1) forces both to have
degree nine in G. Write z for the unique neighbour of x in I and
t for that of y. Moving x,y together to I attains f*, so z≠t by
the own-degree bound one. Also z and t have degree nine. Indeed
I−z+x is independent and w(x)=3, so maximal weight forces w(z)=3.
The same holds at t.

Two useful consequences hold for **every** such pair.

* F−x is 7-colourable. Moving x alone to I gives gap one, so this
  follows by (1) and the high-clique lemma, even though I+x has an edge.
* I'=I−z+x is again an independent side of gap two. In
  F'=F−x+z the vertices z,y are nonadjacent highs. In particular
  F' is not 7-colourable and F'−z is.

This makes the two-unit case different from a standalone classification
of 8-critical graphs. One must have a new obstruction after every exchange.

## 4. All highs are inside each critical witness

Let M be a vertex-minimal induced subgraph of F that is not 7-colourable.
It has minimum degree seven. Write n=|M|, h for its number of degree-eight
vertices, and b=e_F(M,F−M) for its edge boundary **in F**.

By the high-clique lemma two degree-eight vertices of M are nonadjacent.
Both are saturated in F, so any high of F outside M would make an
independent triple with them. Hence H⊆M. Each boundary edge has a
different endpoint in M, of degree seven in M and eight in F. Therefore

    |H| = h+b.                                               (2)

This proof also applies to F' after any exchange.

## 5. The boundary alternative

Fix nonadjacent degree-eight vertices x,y of M, and z as above. Set
a=|N_G(z)∩M|, counting x. Choose a vertex-minimal uncolourable induced
M' in F'. By §4 it contains z and y.

Every nontrivial edge cut of an 8-vertex-critical graph has size at
least seven. Otherwise 7-colour both proper sides independently and
randomly permute one palette. The expected number of conflicts is less
than one. Apply this first to M' split between M−x and the rest. Both
parts are nonempty, witnessed by y and z. Hence

    7 ≤ b + a − 1.                                           (3)

If M' uses a vertex of F−M, cut off all those vertices instead. At most
b edges return to M−x, and at most 9−a to z, giving

    7 ≤ b + 9 − a.                                           (4)

Consequently if b≤2, (3) and (4) cannot both hold. In this case

    M' ⊆ (M−x)+z,     a≥8,     |M'|≤|M|.                    (5)

The middle inequality uses minimum degree seven at z in M' and the
additional neighbour x in M. If M was chosen of smallest order across
all independent sides of gap two, then M'=(M−x)+z on vertices.
For this last choice its new boundary in F' is b+(9−a). The exterior
F−M is unchanged, x had no edges to it, and z has 9−a edges to it.
The change in the sum of internal degrees is instead −2(9−a).

**No regular witness is possible.** If M were 8-regular then b=0.
All neighbours of z in M would be highs of F whose only neighbour in
I is z. They form a clique by §3, so there are at most six of them
since G is K8-free. This contradicts (5). In particular the regular
C5[K3] obstruction disappears here without a classification theorem.

## 6. Numerical bounds and a further constraint

Since M is irregular, H is a proper subset of M unless b accounts for
every low. Even in that latter case we need to bound |H|. If F[H] were
not 7-colourable, take a minimal induced witness inside H. By §4 it
contains all of H. It need not be regular if H has edges leaving H.
The following argument handles this case separately.

If H is 7-colourable then |H|≤14 by α≤2. Otherwise M=H by minimality.
Deleting any vertex gives |H|≤15. If equality holds, the complement
of M is triangle-free of minimum degree six on 15 vertices. It cannot
be bipartite since then M contains K8. On a shortest odd cycle of
length q≥5 each vertex outside has at most two neighbours on the cycle
(three would give a shorter odd cycle by taking an odd gap).
Counting incidences gives 6q≤30, so q=5, with equality. Each outside
vertex therefore sees two nonconsecutive cycle vertices. Group the
vertices by their two cycle neighbours, putting a cycle vertex in its
own corresponding group. Edges are possible only between consecutive
groups by triangle-freeness. Each pair of groups flanking one group
has total size at least six. Summing gives equality everywhere, so every
degree is six in the complement. This makes M regular, excluded in §5.
Thus in all cases h+b≤14.

By [Kostochka–Yancey, Theorem 3](https://arxiv.org/pdf/1209.1050),
applied to an edge-minimal non-7-colourable spanning subgraph of M,

    (54n−40)/14 ≤ e(M) = (7n+h)/2,
    5n ≤ 7h+40 ≤ 138−7b.                                    (6)

The spanning property follows by vertex-minimality. Since n−h is even,
n≤26 (if n=27 then h≥14 and h must be odd). For b≥3 we get n≤23.
For b≤2 every nonadjacent high pair of M obeys (5).

Here is an additional count for b≤2. If h≥10 every high of M has
a non-neighbour among the highs of M. Let m count the distinct vertices
of I adjacent to these h highs. Each serves a clique of size at most six
and has at least eight neighbours in M by (5). Counting edges from M to I,

    8⌈h/6⌉ ≤ 8m ≤ h + 2(n−h) − b.                            (7)

In fact for h≥10 the same argument applies to each of the b boundary
vertices. Such a vertex u is high in F and misses a high y of M.
Exchange u for its unique I-neighbour. The proof of (3)–(5) uses
only that u,y belong to M and are nonadjacent highs of F, and works
unchanged for containment and a≥8. Thus we may count all anchors of H
in m and replace h by h+b inside the ceiling on the left of (7).

## 7. An extremal witness and forced common neighbours

Choose (I,M) first minimising n over all independent sides of gap two
and their induced witnesses, then maximising b. This pair exists by
finiteness. If b≥3 we already have n≤23. Suppose b≤2. For **every**
nonadjacent pair x,y of degree-eight vertices in M, the neighbour z of
x in I satisfies

    N_G(z) ⊆ M,
    N_M(x) ∩ {u : d_M(u)=7} ⊆ N_G(z).                         (8)

Indeed (5) and minimal n give the whole replacement on n vertices.
Maximal b forces a=9 by the boundary formula following (5). If a low
neighbour u of x misses z it has degree six in the replacement, impossible.
In addition the replacement has the same n and b, so (8) can be used
again there. This gives a finite set for all sequences of **these**
exchanges. Let Z be the set of vertices of the initial I that ever
enter the witness along any such sequence. At first entry all nine
neighbours are in the preceding witness by (8), and none can be in
the initial I by independence. The exterior F−M stays fixed. Thus all
nine neighbours are in the initial M. Counting at the initial division,

    9|Z| ≤ e_G(M,I) ≤ 2n−h−b ≤ 38.

The last inequality uses (6), n≤26 and parity. Consequently |Z|≤4 and
every reachable witness is inside the **same set of at most 30 vertices**
M∪Z, even when different sequences are used.

If G is a vertex-minimal BK counterexample and |Z|=4, this set is all
of G. Indeed its edge boundary in G is at most 2n−h−36≤2. A proper
nonempty set has at least eight boundary edges by the same permutation
argument as in §5 using eight colours. Otherwise, for a vertex-minimal
counterexample of order greater than 30, at most three initial
independent vertices are used and the region has at most 29 vertices.

In particular when h≥10, group the h degree-eight vertices of M by
their unique neighbour in I. Each group is a clique of size at most
six. Every low sees vertices from at most two groups, since (8) forces
it to see each corresponding I-vertex and it has at most two neighbours
outside M. A low incident with a boundary edge sees at most one group.
The lower bound 8m in (7) becomes 9m when counting just the groups of
these h vertices. All of this holds throughout the indicated exchanges.

There is a further restriction on the interface when h≥10. Form a
graph on vertices that ever move, joining two whenever they are swapped
at any reachable state. A vertex of the initial M that never moves
always has degree seven in the current witness, since any high could
move. Its adjacency to the two ends of each exchange must therefore be
the same. So it sees whole connected components of this exchange graph
or none of them. Each component has a constant positive number of
vertices on the independent side, since swaps preserve that number and
some swap uses it. The fixed vertex can see at most two components.

The [arithmetic check](../research/check_several_blocks.py) enumerates
integer consequences only. It does not check graph existence.

## 8. Two initial independent vertices cannot suffice when h≥10

Assume the extremal small-boundary case of §7, h≥10 and G a vertex-minimal
K8-free counterexample (so in particular connected). Let D be all vertices
that ever move. Each has degree nine and has all neighbours in the initial
M∪Z, by (8) and saturation at the time it moves. No fixed vertex of I
meets D. At every state exactly k=|Z| vertices of D are in the independent
side. In fact α(G[D])=k. Otherwise replacing Z by a larger independent
subset of D increases the independent weight since all these vertices
have weight three. We have k≥2 by §3.

Suppose k=2. Write J for the complement of G[D]. It is triangle-free.
The two current independent vertices give an edge of J. Every adjacent
edge of J can be reached in one step. Indeed, to change {z,t} to {x,t},
triangle-freeness forces x adjacent to z in G. Its only neighbour in
the independent side is z. It is therefore high in the witness, since
it has degree nine and no neighbours in the fixed exterior F−M.
As h≥10 it can move. Conversely each move changes just one end of the
edge. Every moving vertex occurs on such an edge, so J is connected.
The exchange graph of §7 joins the ends of all two-edge paths of J.
Its components are therefore the classes of even-walk reachability.

**If J is not bipartite**, the exchange graph is connected. Since
|D|≥h+2≥12, a fixed vertex cannot see all of D. By §7 there are no edges
from D to fixed vertices, so G=D. Put p=|D|. In this case M has p−2
vertices and the two independent vertices send 18 edges to M. Hence
18=2(p−2)−h and p≥16. The triangle-free graph J is (p−10)-regular.
Counting incidences with a shortest odd cycle as in §6 gives
5(p−10)≤2p, so p=16.

Now J is 6-regular on 16 vertices and has a perfect matching. Here are
details using [Tutte's theorem](https://ti.inf.ethz.ch/ew/courses/GT05/lectures/PDF/lecture6f.pdf).
If deleting s vertices leaves more than s odd components, it leaves at
least s+2 by parity. Each odd component of order j≤5 sends at least
j(7−j)≥6 edges to the deleted set, so at least two odd components have
order at least seven. Counting vertices gives 16≥s+14+s, hence s≤1.
Connectedness excludes s=0. At s=1 a seven-vertex component would
have minimum degree at least five, impossible since the two ends of
an edge in a triangle-free graph have disjoint neighbourhoods.
The matching gives an 8-colouring of G, a contradiction.

**If J is bipartite**, its parts C and E are the two exchange components,
each a clique in G of order at most seven. By §7 the fixed neighbours
are common to an entire part, so the G-edges between C and E have
constant degree on each side. If |C|=7 no fixed vertex sees C, hence
exactly 21 edges run between C and E. Since 5≤|E|≤7 and |E| divides
21, we get |E|=7. Neither part then has a fixed neighbour and G=D.
But J is regular bipartite of positive degree, so Hall gives a perfect
matching and even a 7-colouring of G. The same applies with C,E reversed.

Thus |C|=|E|=6 because |D|≥12. All ten moving vertices currently in M
must be high, so each sees exactly one of the two independent vertices,
namely the one in its own part. The constant cross-degree is zero.
Consequently C has four common fixed neighbours, pairwise nonadjacent
since an edge between them would complete a K8 with C. They all lie
in M. Inside M we now have a K5 (the five current members of C) joined
to those four independent vertices, with no other contacts from the
K5. Delete these nine vertices and 7-colour the remainder by minimality.
Each of the four has at most two neighbours in the remainder, so its
list has size at least five. Pair them arbitrarily. Each pair can
share a colour, leaving five colours for the K5. This contradicts the
choice of M and finishes the proof that k≥3.

In particular for a vertex-minimal K8-free counterexample of order
greater than 30 with gap two, the extremal witness satisfies at least
one of the following.

* b≥3 and n≤23.
* b≤2 and h≤9, in which case n≤19 by (6) and parity.
* b≤2, h≥10 and exactly three initial independent vertices enter.
  The moving region M∪Z has at most 29 vertices, α(G[D])=3, and
  each fixed vertex in M touches at most two exchange components.

## 9. After the cut argument

In the minimum-order setting explained in [Three participants](THREE_PARTICIPANTS.md),
for |G|>30 the extremal witness of §7 must have b≥3, h≤11 and n≤23.
The b≤2 analysis above supplies the ingredients for the contradiction.
For the weaker assumption of vertex-criticality alone, the following
earlier scope still applies.

In the K8-free branch, gap zero and one are excluded. At gap two every
maximum-weight independent side must exhibit the irregular witnesses
above, with the exchange condition holding at every such side. A finite
test for a **single witness** can use (2), (5), (6), (7) and, for b≤2,
the simultaneous requirements that each of the indicated replacements
is still not 7-colourable. Section 7 bounds the exchange region for
the small-boundary extremum only. Larger gaps and divisions where an exchange can
uncover a K8 remain open. These arguments do not establish BK.
