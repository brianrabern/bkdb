# Two expensive edges in the (7,1) division

**Status — argued.** This note has not been checked in Lean.

Paper proof for scrutiny, not checked in Lean. This note supersedes the
order restrictions in the earlier notes. It uses only the r=7 part of
[the high-clique lemma](CLIQUE_HIGHS.md), the [small witness lemma](SMALL_WITNESSES.md),
and the local result in [Exchange boundary](EXCHANGE_BOUNDARY.md).
Those are local lemmas. Their older applications to G are unnecessary.
The proof below does not use the earlier cut of size eleven, the
classification on 17 and 18 vertices, or a graph SAT result.

## Statement

Let G be a finite simple vertex-critical graph of chromatic number nine,
maximum degree at most nine, and no K8. Put w(v)=d_G(v)−6, extend w by
summing, and write e(B) for the induced edge count. Define

    P = max_B (w(B)−2e(B)),       W = max_{I independent} w(I).

**Then P−W≥3.** Consequently in every least (7,1) division at least
three matching edges on the one-colour side have both ends of degree nine.

In the language of [§48](https://github.com/brianrabern/bkdb/blob/75e37cd/docs/TOWARD_BK9.md),
this excludes the entire two-edge case in Case B. It does not determine
whether a pair taken from a larger matching can be inserted, or solve
(P2) for arbitrary matchings.

G has minimum degree eight and maximum degree nine by criticality and
Brooks. Every nontrivial cut has at least eight edges. Otherwise colour
the two proper sides independently with eight colours and randomly
permute one palette. The expected number of conflicts is less than one.
We also use [Cranston–Rabern on claw-free graphs](https://arxiv.org/abs/1206.1269):
G cannot be claw-free.

## 1. The gap

The objective e(F)−7|F|+e(B)−|B| for F=G−B differs from
2e(B)−w(B) by a constant. Thus the gap at B is g=P−w(B)+2e(B).
For any independent X in F, adding X to B improves the objective by

    Σ_{x∈X} (2d_F(x)−6−d_G(x)) ≤ g.                        (1)

At gap zero both own-side degree bounds hold by single-vertex moves.
In particular B induces a matching and isolates. Removing a cheaper
endpoint of each matching edge leaves an independent set. The gap
increases by one for each edge with both ends of degree nine and zero
for every other edge. This proves the stated consequence once the gap
bound is proved.

For g≤2 we have Δ(F)≤8. The set H of degree-eight vertices in F has
independence number at most g. At g≤1 the high-clique lemma gives a
7-colouring of F. Therefore P−W≥2, as F cannot be 7-colourable when
B is independent. Suppose P−W=2. Take a maximum-weight independent
set I and write F=G−I.

For nonadjacent x,y in H, equality in (1) gives d_G(x)=d_G(y)=9.
Their unique neighbours z,t in I are distinct, since I+x+y attains
gap zero. Both z,t have degree nine by maximality of w(I), replacing
one by its private neighbour. F−x is 7-colourable by gap one. Also
I'=I−z+x has maximum weight, and z,y are nonadjacent highs of
F'=F−x+z. In particular F'−y is 7-colourable.

## 2. Witness bounds

Take an induced vertex-minimal non-7-colourable M in F. Choose (I,M)
minimising n=|M| over all maximum-weight independent sides and all
such witnesses, then maximising b=e_F(M,F−M). Let h count degree-eight
vertices in M. Every other vertex has degree seven. There are two
nonadjacent degree-eight vertices of M by the high-clique lemma.
Neither has any F-neighbour outside M. A high of F outside M would
give an independent triple in H. Thus H⊆M, and

    |H|=h+b,       2e(M)=7n+h.                              (2)

The containment holds for every witness at every maximum-weight side.

We claim h+b≤14. If F[H] is 7-colourable this follows from α(H)≤2.
Otherwise M=H, and deleting one vertex gives n≤15. At equality the
complement is triangle-free of minimum degree at least six. It cannot
be bipartite since M has no K8. On a shortest odd cycle of length q≥5,
each outside vertex has at most two neighbours (three or more yield
an odd gap of length at most q−4, hence a shorter odd cycle). Counting
incidences gives 6q≤30. Thus q=5 and every outside vertex has two
nonconsecutive cycle neighbours. Group vertices by these two neighbours,
including the cycle vertices themselves. Only consecutive groups can be
adjacent by triangle-freeness, indexing a group by the cycle vertex
with the same neighbours on the cycle. The two groups flanking each
group have total size at least six, hence exactly six by summation.
So the complement is 6-regular and M is 8-regular.

We show directly why regularity is impossible. Then b=0, and for nonadjacent
highs x,y as in §1, the neighbours of z in M form a clique (two
nonadjacent ones cannot share z), hence number at most six. So
M−x+z is 7-colourable by greedy extension. The rest of F' together
with z is a subgraph of F'−y, also 7-colourable. Match the colours
at z to colour F', impossible.

The refined [Kostochka–Yancey theorem, Theorem 10](https://arxiv.org/pdf/1408.0846)
gives

    54n−14e(M) ≤ 26,      equivalently 5n ≤ 7h+26.           (3)

Indeed take a minimal non-7-colourable spanning subgraph, spanning
by vertex-minimality. It is 8-critical and not 8-Ore. In the last
composition of any nontrivial 8-Ore graph, splitting a vertex of degree
at least seven gives a part of degree at least four, added to an
endpoint of degree at least six after edge deletion. The result would
have maximum degree at least ten. K8 itself is excluded. The theorem's
constant is max(2k−6,k²−5k+2)=26 for k=8, and restoring edges can
only decrease potential.

If h≤8 then (3) gives n≤16, impossible by the small witness lemma.
Hence **9≤h≤14 and b≤5**. In particular the five-edge local lemma
applies immediately. This is where the refinement in §48 saves the
order-17 and order-18 cases.

## 3. Exchanges and the whole graph

For nonadjacent degree-eight vertices x,y of M exchange x with z as
in §1. By the [local lemma](EXCHANGE_BOUNDARY.md#local-lemma), M−x+z
is not 7-colourable. Its order n makes it another minimal witness by
the extremal choice. Its boundary in F' is b+9−|N_G(z)∩M| since x had
no neighbour in F−M. Maximality of b forces all nine neighbours of z
to be in M. Thus the new witness is again extremal with the same n,b,h.

Repeat all such moves. The exterior F−M stays fixed. Let Z be the set
of initial I-vertices ever entering the witness along any such sequence.
At first entry all nine neighbours of each are in the then witness, and
none is in the initial I. Thus all nine are in the initial M. At least
two can enter by the nonadjacent pair.

For T⊆Z, put U=M∪T. Then

    e_G(U,V−U) ≤ 2n−h−9|T|.                                 (4)

If h=9 then (3) and parity give n≤17, so taking two members leaves
at most seven edges. If h≥10 then (3) gives 2n−h≤34. Indeed for
h≤13, (9h+52)/5≤33.8, and at h=14 we have n≤24. So taking any
three members, if available, again leaves at most seven edges.
By the cut bound this means U=G, including I=T and F=M.

For h≥10 we must exclude |Z|=2 before using this conclusion. Here
are the details, also giving a shorter version of the argument in
[Several blocks §8](SEVERAL_BLOCKS.md). Every high of M can move,
since it has at most eight neighbours and there are at least ten highs.
Let D be the vertices that ever move. Each has degree nine and no
neighbour outside the initial M∪Z (at its move it has eight neighbours
in the witness and just its exchange partner outside). Therefore
α(G[D])=2, since a larger independent set could replace Z in I.
At every state the two members of D on the independent side form
an edge of the triangle-free complement J of G[D]. Every adjacent
edge of J can be reached in one move. Indeed to change zt to xt,
x sees z in G by triangle-freeness, and is high in the witness
since it has degree nine and sees only z outside. All D occur on
reachable edges, so J is connected.

A fixed vertex in the initial M is always of degree seven in the
witness since every high moves in some continuation. Thus it sees
both ends or neither end of every swap. Every length-two path in J
has exchangeable ends. If J is not bipartite there is just one
even-walk class, so fixed vertices see all or none of D. As |D|≥12,
none sees D, and connectedness gives G=D. This is claw-free, impossible.

If J is bipartite, its parts are cliques of orders at most seven, each
with uniform adjacency to the fixed vertices. The edges between them
in G have constant degree on each side. A part of size seven has no
fixed neighbours, so sends 21 edges to the other. Its order is between
five and seven and divides 21, hence it too has size seven. Again G=D.
Otherwise both have size six. The ten moving vertices in M are all
high, so each sees only the independent vertex of its own part outside
M. The constant cross-degrees are zero. A six-clique thus has four
common fixed neighbours, independent by K8-freeness. In M the five
remaining members of this clique see only those four and one another.
Delete these nine vertices, colour the remainder of M with seven
colours, and pair the four independent vertices arbitrarily. Each
has at least five available colours, so each pair can share one.
This leaves five for the clique, impossible.

We have proved F=M in every remaining case. Write k=|I|, equal to two
if h=9 and three otherwise. Every member of I has degree nine. Let D
now denote **all degree-nine vertices of G**, and L the degree-eight
vertices. Write d=|D| and t=|L|. Then

    |G|=n+k,       t=2n−h−9k,       d=n+k−t.                 (5)

## 4. Every independent k-set in D controls the degrees

For any independent k-set S in D, w(S)=3k=W. The entire G−S is
a minimal witness since its order is n and G is not 8-colourable.
Also S is maximal independent since weights are positive. Every vertex
of L therefore sees **exactly one** member of S, and every vertex
of D−S sees one or two. In particular α(G[D])=k.

If k=2 then n≥15 by Gallai as in the small witness lemma. No
independent triple contains a degree-nine vertex, since its weight
would be at least seven. Hence the non-neighbours of any degree-nine
vertex form a clique of order n+2−10≤7. Thus n=15 and t=3 by (5).
For every low its neighbours in D form a clique, since it cannot
see an independent pair there. It sees at most six of D by K8-freeness
and hence both other lows. Now there is no independent triple at all,
making G claw-free.

Suppose k=3. Equations (2), (3), (5), nonnegativity of t and parity
give exactly the following numerical possibilities.

| h | n | d | t |
|---|---|---|---|
| 11 | 19 | 22 | 0 |
| 12 | 20 | 22 | 1 |
| 12 | 22 | 20 | 5 |
| 13 | 21 | 22 | 2 |
| 13 | 23 | 20 | 6 |
| 14 | 22 | 22 | 3 |
| 14 | 24 | 20 | 7 |

If t=0 the centre of any claw would see an independent triple in D,
contradicting the one-or-two condition. So t>0.

## 5. The high neighbours of the lows

For v in L write A_v=N(v)∩D. This set is a clique. Indeed if x,y
in it were nonadjacent, each has at most eight neighbours in D.
Among d≥20 vertices of D there is a third missing both, giving an
independent triple meeting A_v twice. Thus |A_v|≤6. Also D−A_v
has independence number at most two since every independent triple
in D meets A_v. Any K8-free graph of maximum degree nine and independence
number at most two has order at most 16. To see this, for order p≥17
its triangle-free complement has minimum degree at least p−10.
Bipartiteness would give K8, while a shortest odd cycle of length
q gives 5(p−10)≤q(p−10)≤2p, impossible. Hence

    4 ≤ d−16 ≤ |A_v| ≤ 6.

The distinct sets A_v are disjoint. For distinct sets A,B choose
x in A−B, interchanging names if needed. Among D, x has at least
d−1−8≥11 non-neighbours other than itself. Those outside B form a
clique since an independent triple cannot miss B. Thus at least four
are in B−A. If A and B intersect, a common vertex sees the rest of
their union and two lows, giving |A∪B|≤8. Then |A|=4, and A is not
contained in B by the choice of x. Applying the same count from B−A
gives |A−B|≥4, a contradiction.

Every vertex x of D lies in an independent triple in D. Its at least
d−10≥10 non-neighbours there cannot form a clique. Every such triple
meets each distinct A_v exactly once, so there are at most three
distinct sets. If there are three, they cover D by the preceding
observation, but their total size is at most eighteen.

If there is just one set A of size a, the cut around L∪A has size
a(10−a−t). For d=22 we have a=6 and t≥3 (each low needs two low
neighbours), giving at most six. For d=20 we have t≥5 and a≥4,
giving at most four. Both violate the cut bound.

Finally suppose there are two sets A,B. Put C=D−(A∪B), so |C|≥8.
Every independent triple in D uses one vertex from each of A,B,C.
If two vertices of C are nonadjacent, there can be no third in D
missing both. Their neighbourhoods in D must cover d−2≥18 vertices,
so d=20, and those two neighbourhoods are disjoint. In particular G[C]
has no induced three-vertex path. Its components are cliques, exactly
two since C cannot be a clique and has no independent triple.

Each component has size at least five. Take a vertex in it and an
independent triple containing it. The member x of that triple in A
has at least eleven non-neighbours in D, none of them in A and at
most six in B. Those in C form a clique and include our chosen vertex.
So x sees the entire other component, of size at least five by applying
the same reasoning to that component. Since x also sees the rest of A
and at least one low, |A|≤4 and the other component has size at most
five. Reversing components and interchanging A,B gives |A|,|B|≤4
and both components of size at most five. This gives d≤18, impossible.

This proves the claimed gap bound. No lower bound on the order of G
was used. Larger gaps and the case with an eight-clique remain open here.
