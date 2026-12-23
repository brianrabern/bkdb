# Toward Borodin–Kostochka at Δ = 9, after K6 (20 December 2026)

**Status: nothing here is a proof of K7, K8 or K9 at Δ = 9. No rung was gained.** This file records what was
tried after K6 (proved in Lean by `cvlessis/bkdb`, `proofs/k6-free`), what stops, and which statements would
suffice. Labels as in `docs/FOR_K6_FREE.md`: **argued**, **quoted** (a published theorem, taken from its abstract
or an extract, not from the full text), **open**.

## 1. Where things stand at Δ = 9

| Every graph with χ ≥ Δ = 9 contains | Source |
| --- | --- |
| K5 | Borodin–Kostochka; Cranston–Rabern arXiv 1305.3526 (quoted) |
| a K4 of vertices of degree 9 | Cranston–Rabern (quoted) |
| K6 | `proofs/k6-free`, Lean (`docs/EXTERNAL_K6.md`) |
| K3 ∨ E6 (a triangle with six common neighbours) | **equivalent to the conjecture** (Cranston–Rabern arXiv 1203.5380, quoted) |

Galindo–McDonald (arXiv 2408.12693, quoted) get K3 ∨ E6, or K3 ∨ E6 minus a few edges, for vertex-critical graphs
under forbidden-substructure hypotheses, with (2,3,3) Mozhan partitions. So the target is K3 ∨ E6, not K9, and the
known unconditional results stop at K6.

## 2. What a published theorem gives for free (argued from one quoted theorem)

**Quoted** (Rabern, arXiv 1202.5855, with p = 1): a vertex-critical graph F with χ(F) ≥ Δ(F) ≥ 4 whose vertices
of degree at least χ(F) induce a graph with clique number at most (χ(F) + 1)/2 − 2 is K_χ(F) or O5.
The bound is 1 for χ = 6, 2 for χ = 7 and 8, 3 for χ = 9.

Let G be vertex-critical with χ = Δ = 9 and no K9. Peel maximal independent sets: I_1 maximal independent in G,
I_2 maximal independent in G − I_1, and so on. After j steps every remaining vertex has a neighbour in each
I_i, so Δ(G − I_1 − … − I_j) ≤ 9 − j while χ ≥ 9 − j. Apply the theorem to a vertex-critical induced subgraph
F of what remains with the same chromatic number. Call a vertex *exact* if it has degree 9 in G and exactly one
neighbour in each I_i peeled so far.

* **j = 0.** The vertices of degree 9 contain a K4 (this is Cranston–Rabern's statement).
* **j = 1.** For every maximal independent set I_1: G − I_1 contains K8, or a **triangle of exact vertices**.
* **j = 2.** For every such I_1, I_2: what remains contains K7, or a **triangle of exact vertices**.
* **j = 3.** For every such I_1, I_2, I_3: what remains contains K6, or an **edge of exact vertices**.

(**argued**: in each case χ(F) = 9 − j, or F is a larger complete graph by Brooks; the high vertices of F have
degree exactly 9 − j in F, hence degree 9 in G and exactly one neighbour in each I_i.)

Consequences.

1. **K8 at Δ = 9 would follow from: every vertex-critical G with χ = Δ = 9 has a maximal independent set I such
   that no triangle of G − I consists of vertices of degree 9 with exactly one neighbour in I.** Likewise K7
   with two peeled sets. (**argued**; whether such sets exist is **open**.) These are statements about
   independent sets only; no optimal partition is involved.
2. For a search for a counterexample these are necessary conditions that hold for *every* choice of the
   peeled sets, which makes them strong filters on a candidate graph.
3. The (k, r) frame of `docs/archive/FRAME.md` is the same thing with the r peeled sets chosen together, as the
   r-colourable side of an optimal partition; "exact" is "high in J".

## 3. Why the engine of the K6 proof stops at r = 3 (argued)

Read from §2 of their manuscript, for a split 8 = k + r at Δ = 9.

* **The witness count.** A vertex that would spoil a departure has at least k − 1 neighbours on the large side,
  r in the rest of the small side and r on the mark: k + 2r − 1 in all, against Δ = k + r + 1. This is a
  contradiction exactly when r ≥ 3. At r = 2 it is an equality (such vertices exist only with degrees exactly
  5, 2, 2), and the bound "at most two witnesses" becomes "at most three of one kind and any number of the
  other", so it can happen that no departure is permitted. At r = 1 the count is two short.
* **The marks.** For r = 3 the mark is a K4, and a tracked triangle stays inside one 5-clique. For r = 2 the
  mark is an odd cycle and the tracked object is a path whose vertex set changes by one vertex per visit, with
  nothing confining it. For r = 1 the mark is an edge, the tracked object is a single vertex, and successive
  tracked vertices only form a walk in G.
* **The step "every high lies in R_0"** therefore has no proof for r ≤ 2. If it held, the highs would induce a
  bipartite graph (r = 2) or an independent set (r = 1), and §2 above would give K7 and K8, up to the open
  lemma of `docs/FOR_K6_FREE.md` §4 about non-removable vertices.
* **Tight states.** In a graph that has K6 but no K7 a (5,3) state can have the hole inside a K6 component of
  A + h, so the first step of their §2 is no longer available. Keeping r = 3 and asking for a larger clique
  does not work as it stands.

So the K6 argument does not extend by changing parameters. K_{Δ−3} is what it gives (r = 3 is the smallest r
with a contradiction in the count, hence the largest k).

## 4. Targets, in the order we would try them

1. **The open lemma on non-removable vertices** (`docs/FOR_K6_FREE.md` §4 and §2 item 3). It is needed by every
   rung, because the published theorems are about vertex-critical graphs and the partition only controls
   removable vertices. Lean tools for it exist (`proofs/k6-free-additions/Cross.lean`).
2. **The (6,2) split with triangle marks only.** The equality case of the count leaves witnesses with degrees
   exactly 5, 2, 2. Decide whether those can be excluded; if so, extend to longer odd cycles with the odd-cycle
   tools of `research/club-k6-lean/BK/`.
3. **The independent-set statement of §2**, attacked directly: choose I by an extremal rule and show that a
   triangle of exact vertices can be destroyed by a local exchange. One exchange was tried by hand (replace the
   unique neighbour a of an exact vertex x by x); it preserves a triangle whose three vertices have the same
   neighbour in I, so K4's with one vertex in I are the first case to handle.
4. **A density argument with the degree cap.** Kostochka–Yancey gives average degree at least 8.75 − 4.75/n for
   a 9-critical graph that is not K9 (`docs/FOR_K6_FREE.md` §5); the conjecture is the statement that with
   Δ ≤ 9 no such graph exists. Galindo–McDonald describe graphs with χ = Δ = 9 and average degree above 8.75
   that avoid their substructures but are not vertex-critical (quoted). A potential-method proof that uses
   Δ ≤ 9 would be a different route from all of the above.

## 5. What was tried in this round, and the result

* r = 1 and r = 2 versions of the reference-state argument, by hand: they fail for the reasons in §3.
* Forcing common neighbours of the K4 mark in a (5,3) state (to reach K3 ∨ E6 directly): in a 5-colouring of
  A, each unique supplier of a colour at a mark vertex is either adjacent to the whole mark or has three
  neighbours in the rest of R that block it. Nothing forces the first alternative. No result.
* Using the K6 theorem as a black box on subgraphs of a counterexample: gives nothing beyond "every
  non-8-colourable induced subgraph contains K6".

## 6. Two normalisations of a counterexample, and why "s" runs out (20 December, later)

The table of `docs/FOR_K6_FREE.md` §5 is about a 9-critical spanning subgraph G′ (edges deleted). The author of
`proofs/k6-free` passed on a second table, for a counterexample G of minimum order and, among those, with the
maximum number of edges (edges added): if every vertex of degree 9 has at most s neighbours of degree 9, the
order is at most 8, 9, 9, 9, 10, 12, 15, 25 for s = 1, …, 8, and unbounded for s = 9.

**Reproduced (computed), from one fact:** in such a G the vertices of degree 8 form a clique K_l, l ≤ 8. Then each
has 9 − l neighbours of degree 9, there are l(9 − l) ≤ 20 edges between the two kinds, and
n ≤ l + l(9 − l)/(9 − s). Maximising over l gives exactly the eight numbers above (for s = 1 after excluding
K9). We do not know that this is how the table was obtained; it is the count that reproduces it.

**The fact (argued; one quoted lemma).** If x, y have degree 8 and are not adjacent, G + xy has the same order,
more edges, Δ ≤ 9 and χ ≥ 9, so it is not a counterexample and contains a K9 through x and y. Then G contains a
K8 (the K9 minus y) and y has seven neighbours in it. Cranston–Rabern (arXiv 1203.5380, quoted): in a
vertex-critical graph with χ = Δ ≥ 9 of minimum order, a vertex outside a (Δ − 1)-clique has at most four
neighbours in it.

**Consequences.**

* At most 20 vertices of degree 9 have a neighbour of degree 8. So for n ≥ 29 some vertex of degree 9 has nine
  neighbours of degree 9: in this normalisation the column s = 9 is not one case among nine, it is every
  counterexample on at least 29 vertices. A bound for s = 9 is a bound on the order of a counterexample
  outright. No count of low and high neighbours can give it, and neither can Kostochka–Yancey (the average
  degree is at least 9 − 8/n, above 8.75).
* The two tables are about different graphs and do not combine: G is as dense as possible (at most 8 vertices
  of degree 8), G′ as sparse as possible (at least 0.75n − 4.75 of degree 9, possibly many of degree 8).
  Degree statements about G say little about G′.
* What is left in this normalisation is purely local: G is 9-regular outside at most 28 vertices, so the
  question is which graphs can be the neighbourhood of a vertex all of whose neighbours have degree 9.

## 7. The linear term of the cost is free (argued)

In §2 of the manuscript every comparison is between two states with the same |A| (the hole changes side
or one vertex is exchanged for one). So the term −2|A| is never used, and the whole of §2 holds at any state
that minimises e(A) + e(R) among the states with a given |A|. Take |R| as large as possible first, then
e(A) + e(R) as small as possible. At such a state, for **every** v ∈ A the set R + v is not 3-colourable
(otherwise v could move and |R| would grow). Hence every vertex of A has at least three neighbours in R, every
vertex of J has at most six neighbours in J, and every vertex of A with exactly three neighbours in R has them
coloured differently in every 3-colouring of R. This is `Optimal.degIn_J_le_six` and
`Optimal.not_colOn_cross_of_six` of `Cross.lean` without the K6-free hypothesis and for all of A, at the price
of a different optimum. Not in Lean (their `Optimal` is defined with the fixed cost). It does not by itself
settle the open lemma of `docs/FOR_K6_FREE.md` §4.

## 8. An attack plan around the K7 (20 December, later still)

Reported by the author of `proofs/k6-free`, as Lean-verified; **not seen or checked by us**: a counterexample G of
minimum order and, among those, maximum number of edges contains a K7, call it Q, all of whose vertices have
degree 9, and either Q lies in a K8 or every vertex outside Q has at most three neighbours in Q. If that
stands, **the conjecture at Δ = 9 is equivalent to: this configuration cannot occur in such a G.** Everything
below is aimed at that one statement. All of it is **argued**, by hand, unless marked.

**(1) What non-colourability says at Q.** Every vertex of Q has exactly three neighbours outside Q. Let φ be an
8-colouring of G − Q and L(q) the colours not on the three outside neighbours of q, so |L(q)| ≥ 5. φ extends
to G exactly when the lists have distinct representatives. By Hall's theorem, since G has no 8-colouring:

> For every 8-colouring of G − Q, either **two colours are each seen by all seven vertices of Q**, or **six
> vertices of Q see the same three colours**.

In the first case at least 14 of the 21 edges leaving Q go to two colour classes, and each of those classes
needs at least three outside vertices (an outside vertex meets at most three members of Q). If Q lies in a K8,
the same argument on the K8 gives: one colour seen by all eight, or seven vertices seeing the same two colours.
This is the whole content of "G is not 8-colourable" as seen from Q, and it must survive every Kempe change in
G − Q. It is finite and local, and is the natural first thing to put in Lean.

**(2) Constraints available at the same spot.**
* Edge-maximality: any two non-adjacent vertices of degree 8 would force a K9 minus an edge; so the vertices of
  degree 8 form a clique (§6) and almost every outside neighbour of Q has degree 9.
* Minimum order: identifying two non-adjacent vertices x, y with |N(x) ∪ N(y)| ≤ 9 gives a smaller graph with
  χ ≥ 9 and Δ ≤ 9, which must then contain K9. So such a pair forces a K8 inside N(x) ∪ N(y).
* Cranston–Rabern (quoted): a vertex outside a K8 has at most four neighbours in it. Their equivalent form
  (quoted): the conjecture holds if every graph with χ = Δ = 9 contains K3 ∨ E6. **If** the minimal object can
  also be taken K3 ∨ E6-free (this is how their equivalence is proved for their notion of minimal
  counterexample; whether it is compatible with "minimum order, maximum edges" has to be checked), then every
  triangle of Q has at most one common neighbour outside Q, and no outside vertex has three neighbours in a K8
  containing Q.
* Rabern (quoted, arXiv 1209.3646 and thesis): the conjecture holds when every vertex lies in a large enough
  clique; in a counterexample some vertex lies in no K8.
* Hitting sets (from memory, to be checked: King's lemma needs ω > 2(Δ + 1)/3, which is ω ≥ 7 at Δ = 9): a
  stable set S meeting every maximum clique. Then §2 applies to G − S.
* Partition lens: for h ∈ Q, split an 8-colouring of G − h into the six colours on Q − h and the other two.
  The three outside neighbours of h must carry both of the other two colours, for every h and every colouring.
  With an optimal (6,2) state in which Q − h lies on the 6-colour side, all 21 outside edges of Q go to the
  bipartite side and each vertex of Q closes an odd cycle there.

**(3) Order of work.**
1. Verify the reported K7 statement and its strengthening on a clean runner, as was done for K6.
2. Lean: the Hall statement of (1), in both forms.
3. Decide the compatibility question about K3 ∨ E6-freeness. If it holds, add the two consequences above.
4. Enumerate how the 21 edges can leave Q (each outside vertex takes 1, 2 or 3; triangles of Q with a common
   outside neighbour) and, for each pattern, run the Kempe argument: starting from the two colours seen by all
   of Q, exchange one of them with a third colour on the component of an outside neighbour; the alternative of
   (1) has to hold again. The patterns are finitely many; the exchanges are where a computer search or an
   exhaustive Lean case split belongs.
5. Only if 4 leaves a residue: bring in the second neighbourhood, where the vertices are again of degree 9
   outside a set of at most 28 (§6).

## 9. The plan of §8 carried out as far as it goes (20 December, evening)

**Step 1 (verify the reported K7 theorem): not done.** Its Lean is not in `cvlessis/bkdb` as of this writing
(only `proofs/k6-free` is). Everything below is conditional on it only where it says so.

**Step 2 (Lean): done.** `proofs/k6-free-additions/Hall.lean` (Mathlib only; built with Lean 4.37.0 and Mathlib
v4.37.0 on a GitHub runner, Konigsberg branch `check-cvlessis-k6`, run 50684412903; axioms `propext`,
`Classical.choice`, `Quot.sound`):
* `exists_hall_violator`: if G has no 8-colouring and φ properly 8-colours G − Q, some S ⊆ Q has fewer
  available colours than vertices;
* `k7_alternative`: |Q| = 7 and every vertex of Q has at most three neighbours outside Q ⇒ two colours are each
  seen by all seven vertices, or six vertices see the same three colours;
* `k8_alternative`: |Q| = 8 and at most two outside neighbours each ⇒ one colour is seen by all eight, or
  seven vertices see the same two colours.

**Step 3 (is the minimal object K3 ∨ E6-free?): yes, as far as a machine reading of Cranston–Rabern
arXiv 1203.5380 goes (quoted; to be confirmed against the PDF by a person).** A counterexample of minimum order
and then maximum number of edges is a 9-mule in their sense: any "child" of it either has fewer vertices or
the same vertices and more edges (argued). For 9-mules they prove: no K3 ∨ E6 (their Lemma 2.16); no K4 ∨ E5
(Lemma 2.12); **a vertex outside a K8 has at most one neighbour in it** (Corollary 2.11, stronger than the
"at most four" quoted in §6); and for non-adjacent x, y with |N(x) ∪ N(y)| ≤ 9 inside a proper induced subgraph
H, some 8-colouring of H gives x and y the same colour (Lemma 2.14). Consequences at Q: no two outside vertices
are adjacent to the same triangle of Q; in the K8 case all outside neighbours of the K8 are distinct.

**Step 4 (the patterns): done for the local test, and the local test does not finish.**
`research/scripts/k7_census.py` (computed; output in `data/k7_census.json`). A *configuration* is Q plus m outside
vertices with 1, 2 or 3 neighbours in Q and a graph among them, standing for an induced subgraph F. It is
*reducible* if the Alon–Tarsi criterion certifies that F can always be coloured after G − F (lists of size
d_F(v) − 1). This is valid in every graph with Δ ≤ 9 that is not 8-colourable while G − F is; no minimality is
needed.

| outside vertices | configurations | excluded | surviving |
| --- | --- | --- | --- |
| 1 | 3 | 0 | 3 |
| 2 | 32 | 2 | 30 |
| 3 | 602 | 252 | 350 |
| 4 | 24544 | 19653 | 4891 |

What it says:
* **Two adjacent outside vertices, each with three neighbours in Q, sharing one or two of them: reducible.**
  These are the only reducible configurations on two outside vertices.
* **Three outside vertices with three neighbours each: 4 of 76 configurations survive.** Three of the four have
  all three adjacent to the same triangle of Q, which a mule excludes. The fourth: the three are pairwise
  non-adjacent and their neighbourhoods are three triples through one vertex of Q, covering Q.
* **Four outside vertices with three neighbours each: none of 1509 configurations survives.** So at most three
  outside vertices have three neighbours in Q, and Q has at least nine outside neighbours.
* **With pairwise non-adjacent outside vertices nothing else is reducible.** A complete search over all families
  of "heavy" outside vertices (two or three neighbours in Q, each vertex of Q in at most three), up to ten of
  them, found the twelve triple-of-triples configurations and no other minimal reducible one. Outside vertices
  with two neighbours in Q, and all outside vertices with one, are invisible to this test unless there are
  edges among them.
* Four certificates (the two on two outside vertices and two on three) were re-derived by a brute-force count
  of orientations; the counts agree with the expansion. The census as a whole rests on one program (two
  implementations, Python and C, agree on all 602 configurations with three outside vertices). Not in Lean.

* **The K8 case** (a K8 of degree-9 vertices, every outside vertex with exactly one neighbour in it, as in a
  mule): no configuration with up to four outside vertices is reducible; with five, 49 of 3072 labelled
  configurations are, all with at least 8 of the 10 possible edges among the five outside vertices. Run in the
  session with the same program adapted to a clique of eight; not in the committed script. Six outside
  vertices were not finished.

**So the configuration of §8 is not locally reducible.** What survives is light and sparse: at most three
outside vertices with three neighbours, the rest with one or two, and few edges among them. A contradiction has
to use vertices at distance two from Q, or a global argument (Kempe chains, or the contraction lemma for
mules). That is step 5, not started.

## 10. Rabern's papers again: why the K7 fractures, and a different place to stand (20 December, evening)

Sources are **quoted** from abstracts, extracts and machine readings of the PDFs; statements marked **argued** are
ours. None of this is a proof of anything new.

**Diagnosis.** §9 shows the first neighbourhood of the K7 cannot be reduced by lists, and a kernel count (below)
shows the second neighbourhood must have at least about 3.5 vertices per outside neighbour. Around the K7 the
graph branches. An argument that stays local keeps splitting into cases for that reason, and the maximum-edge
normalisation removes the one thing the classical recolouring lemmas need: vertices of degree 8.

**(a) Drop one level and get a low vertex for free.** Rabern, "Coloring graphs with dense neighborhoods"
(arXiv 1209.3646), Theorem 4.4 (quoted): every graph with χ ≥ Δ = k ≥ 9 contains K_k or an **irregular** critical
subgraph with χ = Δ = k − 1. The proof: take v in no (k − 1)-clique, colour G − v, delete a colour class T, and
take a critical subgraph F of G − T through v; there v has degree k − 2. His Conjecture 4.5: every critical
graph with χ ≥ Δ = 8 is regular. **So the conjecture at Δ = 9 follows from: no irregular critical graph with
χ = Δ = 8.** We do not know whether that is easier, or even true; the only known critical graph with
χ = Δ = 8 and no K8 was regular when he wrote.
What it buys, **corrected** (the first version of this paragraph claimed more than is true; see §11): in F
the vertex v is low, so in every (3,4) split of a 7-colouring of F − v it has exactly three neighbours on one
side and four on the other. That it then lies in a K4 and a K5 needs more: the partition with v as special
vertex must have minimum weight among all partitions, with any special vertex (a *proper* partition in the
sense of Kostochka–Rabern–Stiebitz). A low vertex does not give that by itself.

**(b) Kernel magic instead of case analysis.** Kierstead–Rabern, "Extracting list colorings from large
independent sets" (arXiv 1512.08130), with the Kernel Lemma and the orientation lemma of Rabern's short proof of
Brooks' theorem (arXiv 1205.3253), all quoted. In the form needed here (argued from those two lemmas): if H is
an induced subgraph, A ⊆ V(H) is independent and at least 2|H| edges of H have an end in A, then some
non-empty induced subgraph of H can be coloured from lists of size d − 1. For a vertex-critical G with χ = 9 and
Δ ≤ 9 this gives, with no cases:
* for every independent set A and every set B disjoint from it, e(A, B) < 2|A| + 2|B|;
* α(G) < 2n/9 (with the reported α ≥ n/8, the independence number is pinned between n/8 and 2n/9);
* every independent set A of degree-9 vertices has more than 3.5|A| neighbours, and the vertices with three or
  more neighbours in A carry fewer than 2|A| edges beyond two each.
At the K7: if the outside neighbours N are pairwise non-adjacent, the second neighbourhood has more than
3.5|N| − 7 ≥ 24 vertices.

**(c) A stable set through every largest clique.** Rabern, "On hitting all maximum cliques with an independent
set", and King's improvement (from memory; threshold ω > 2(Δ + 1)/3, which is ω ≥ 7 at Δ = 9). In the reported
minimal counterexample ω is 7 or 8, so such a set exists; taking it as T in (a) gives F with clique number at
most ω − 1.

**(d) The pieces have names.** Galindo–McDonald (arXiv 2408.12693, quoted): a vertex-critical graph with
χ = Δ = 9 containing none of their structures F, R1, S contains K3 ∨ E6. A 9-mule contains no K3 ∨ E6 (§9). **So
every 9-mule contains F, R1 or S.** R1 and S need vertices of degree 8, of which a maximum-edge mule has at most
eight, in a clique; F has six vertices of degree 9. Their figure was not readable by machine; the definitions
should be compared with the pieces the K7 attack breaks into.

**(e) Two toolkits that pull opposite ways.** The mule lemmas (add an edge, contract an independent set) want
as many edges as possible. The shuffle lemmas (Mozhan, Kostochka–Rabern–Stiebitz, Cranston–Rabern,
Galindo–McDonald) want vertices of degree 8. (a) is the one construction found here that keeps the mule and
still produces a low vertex.

**Proposed order of work.**
1. State and check in Lean the reduction of (a) for the minimal counterexample: the vertex v, the class T
   (through every largest clique if (c) is available), the critical graph F, and the K4 + K5 at v.
2. In F, run the (3,4) shuffle from v using the reported facts about G (the K7, at most three outside
   neighbours per K7 vertex, lows of G in a clique). The question at each swap is only whether the swapped
   vertex has one neighbour in T or two.
3. Put the kernel inequality of (b) in Lean (it is short) and use it wherever a case split is tempting.
4. Compare the fracture pieces with F, R1, S of (d).

## 11. The drop carried out: what is checked, what was wrong, where it stops (20 December, late)

**Lean (checked).** `proofs/k6-free-additions/Drop.lean`, theorem `exists_low_critical` (built on their commit
`a55194f`; Konigsberg branch `check-cvlessis-k6`, run 50686696443; standard axioms). Let U be 8-critical in a
graph with Δ ≤ 9 and v ∈ U. Then there are an independent set T ⊆ U − v such that every other vertex of U − T has
a neighbour in T, and a set F ⊆ U − T containing v that is not 7-colourable while every F − u is, with every vertex
of F having seven or eight neighbours in F and **v exactly seven**. T is the class of a colour that appears on
d_U(v) − 7 neighbours of v, taken as large as possible. This is the construction of Rabern's Theorem 4.4 for an
arbitrary v; no clique hypothesis is used.

**Correction to §10(a).** The shuffle lemmas (Kostochka–Rabern–Stiebitz, quoted from a machine reading of the
paper) are about partitions of minimum weight over *all* choices of the special vertex:
* Lemma 2.1: in an optimal partition, a special vertex with exactly t_i neighbours in X_i lies in a K_{t_i+1}
  component of G[X_i + x] (an odd cycle if t_i = 2).
* Lemma 2.3: if the optimal partition is *proper* (its special vertex is low), the special vertex is tight in
  every part, and swapping it with a low vertex of one of its cliques gives a proper partition again.
* Lemma 2.4: in a proper partition, a low vertex of one clique that has a neighbour in another clique has the
  same neighbours there as the special vertex.
* Lemma 2.5: a proper partition exists when ω(H(G)) ≤ min t_i − 1, where H(G) is induced by the high vertices.
For F with parts (3,4) Lemma 2.5 would need the high vertices of F to span no triangle, and by Rabern's theorem
they span one unless F = K8. So in F either a proper partition happens to exist, or **every optimal (3,4)
partition has a high special vertex whose tight clique (a K4 or a K5) consists of high vertices of F only**.
High in F means: degree 9 in G, exactly one neighbour in T, all other neighbours in F. These "exact cliques" are
the obstruction, in the same place where Galindo–McDonald's structure F (a K4 of high vertices) sits and where
Cranston–Rabern's K4 of high vertices lives. The low vertex v is there, but nothing found here forces a swap
sequence to reach it.

**What the drop does give at the K7 (argued, then computed).** Take v in the K7 Q of §8 with Q in no K8. The
colour on two neighbours of v is either on two of its three outside neighbours, or on one of them and one vertex
of Q.
* First case: T is disjoint from Q, the seven neighbours of v outside T all lie in F (v has degree exactly 7
  there), so **Q ⊆ F and v is a low vertex of F inside a K7, with exactly one neighbour of F outside Q**; every
  other vertex of Q has at most two.
* Second case: F contains the K6 obtained by deleting one vertex of Q, and v has two neighbours of F outside it.
  Not analysed.
For the first case, `research/scripts/k7_census_low.py` repeats the census of §9 inside F, where a low vertex keeps one
more colour (computed):

| outside vertices | configurations | excluded | surviving |
| --- | --- | --- | --- |
| 1 | 6 | 0 | 6 |
| 2 | 66 | 19 | 47 |
| 3 | 1078 | 681 | 397 |

Two outside vertices with three neighbours each in Q are now reducible whenever their neighbourhoods meet, and
also when they are disjoint and one of them contains v (in G, only adjacent pairs were). But configurations in
which the outside neighbour of v has one or two neighbours in Q survive, as do light, sparse ones in general.

**Where it stops.** The drop is formal and strengthens every local test, but it does not finish: the same two
things remain as in G. (1) Locally: light, sparse neighbourhoods are not reducible. (2) Globally: the cliques
of exact vertices block the shuffle from reaching a low vertex. No argument found here removes either. The
kernel inequality of §10(b) is not in Lean (the Kernel Lemma is not in Mathlib; it is longer than §10 said).

## 12. A smaller target for the end, one more tool, and a limit on local arguments (20 December, later)

Asked to keep pushing. No rung gained. Four things, each labelled.

### 12(a). A partition into dense sets is enough; so "every vertex in a K7" is enough (argued, from one quoted theorem)

**Quoted** (Haxell 2004, as cited in Rabern arXiv 1209.3646 §2 and elsewhere): a graph H of maximum degree D is
strongly (3D − 1)-colourable. That is: add isolated vertices, split the vertex set in any way into sets of size
3D − 1; then H has a proper colouring with 3D − 1 colours in which every set receives every colour.

**Statement.** Let G be any graph whose vertex set splits into sets P_1, …, P_r of size at most 8 such that
every vertex has at most three neighbours outside its own set. Then G is 8-colourable.

*Proof.* Let H have the edges of G that join different sets; its maximum degree is at most 3, and 3·3 − 1 = 8.
Fill each set up to size 8 with isolated vertices. A strong 8-colouring of H is proper on the edges between
sets, and inside a set all colours differ. ∎

A vertex of degree 9 qualifies exactly when it has six neighbours in its set: the set is a K7, or an 8-set in
which it misses one vertex. A vertex of degree 8 needs five.

**Consequence for a minimum counterexample** (using the two quoted mule facts of §9: no K3 ∨ E6, and a vertex
outside a K8 has at most one neighbour in it). Two different maximal cliques of size ≥ 7 that meet share at
least four vertices (count the degree of a common vertex). A K8 cannot be one of them. Two K7 sharing four or
five vertices contain K3 ∨ E6. Two K7 sharing six vertices form a K8 minus an edge, which is an admissible
8-set, and no third K7 meets it (it would give K3 ∨ E6). So the maximal cliques of size ≥ 7 group into
pairwise disjoint admissible sets. Hence:

> **In a minimum counterexample some vertex lies in no K7.** Equivalently, Borodin–Kostochka at 9 follows from:
> every vertex of a minimum counterexample lies in a K7.

Rabern's Theorem 4.3 (arXiv 1209.3646) needs every vertex in a K8 (⅔Δ + 2). The gain of one comes from the
mule facts, which make the cliques disjoint, so Haxell's theorem can be used as it stands. There is no slack:
3·3 − 1 is exactly 8. "Every vertex in a K6" would follow in the same way from the strong colouring conjecture
(strong chromatic number ≤ 2D) at D = 4, which is open.

`research/scripts/dense_partition_check.py` (computed): 7,500 random graphs made of 2 to 9 disjoint K7 with up to three
edges per vertex between them are all 8-colourable. This is a weak check: they are all 7-colourable as well, so
random graphs do not come near the threshold. The statement rests on the quoted theorem, not on the check.

### 12(b). Forcing colours apart on the boundary (argued; the idea is Claim 1 of Haxell–Naserasr)

Let G be a minimum-order counterexample, H a non-empty set of vertices, B the vertices outside H with a
neighbour in H. Let M be a set of new edges on B, none of them an edge of G, with at most d_H(z) new edges at z.
Then G − H + M has fewer vertices and maximum degree at most 9. **So G − H + M is 8-colourable unless it
contains a K9**, and then G − H has an 8-colouring in which the two ends of every edge of M differ.

When is a K9 impossible? If the new edges inside a 9-clique leave three of its vertices untouched, G contains
K3 ∨ E6. So in a mule it is enough that **M has at most three edges**, or more generally that in the graph
G[B] + M no clique has its new edges meeting seven or more vertices. (For one new edge this is: no K9 minus an
edge, which is how Haxell and Naserasr use it.)

This is stronger than the list test of §9, which lets an adversary choose any lists. It is the "add an edge"
half of the child order of Cranston–Rabern, used at the boundary of a deleted set.

### 12(c). What forcing cannot do (argued)

Take a K8 in a mule, all of degree 9. Every outside vertex has exactly one neighbour in it, so capacity one:
M is a matching. Suppose the sixteen outside neighbours are pairwise non-adjacent. The K8 cannot be coloured
when one colour appears on a neighbour of each of the eight (seven colours remain for eight vertices; this is
one of the two cases of `Hall.lean`). Such a choice (one of the two outside
neighbours of each clique vertex, no two joined by M) always exists: the pairs and the edges of M form paths and
even cycles in which they alternate, and taking every second vertex gives it. The same holds at a K7 whose 21
outside neighbours are distinct and pairwise non-adjacent (an independent transversal exists for sets of size 3
and a matching; a second one by the alternating argument).

So **no choice of forced inequalities excludes a clique whose outside neighbours are private and pairwise
non-adjacent.** Together with §9 (lists) and §12(d) (identification) this is the precise form of "the K7
fractures": everything local dies on the light, sparse neighbourhood, and only an argument that looks further
than distance one can touch it.

### 12(d). The census with one identification (computed)

`research/scripts/k7_census_contract.py`. In addition to the list test: delete the configuration except a clique vertex
q and a non-adjacent outside vertex y with d_F(q) + d_F(y) ≥ 9, and identify q with y. The identified graph is
smaller, has maximum degree ≤ 9 and no K9 (a K9 would be a K8 with q and y outside and adjacent to all of it),
so q and y can be given one colour; the rest then has one more colour at every common neighbour.

| outside vertices | configurations | excluded, lists only (§9) | excluded with identification | surviving |
| --- | --- | --- | --- | --- |
| 1 | 3 | 0 | 0 | 3 |
| 2 | 32 | 2 | 5 | 27 |
| 3 | 602 | 252 | 344 | 258 |
| 4 | 24544 | 19653 | 21834 | 2710 |

By numbers of neighbours in the K7, at four outside vertices: 3,3,3,3: 0 of 1509 survive; 3,3,3,2: 1 of 3820;
3,3,3,1: 1 of 1808; 3,3,2,2: 21 of 4124. At the other end 2,1,1,1 and 1,1,1,1 survive entirely (280 of 280,
78 of 78). Same picture as before, sharper at the heavy end: heavy outside vertices are nearly excluded, light
ones are untouched. Survivors for up to three outside vertices are in `data/k7_census_contract.json`.

### 12(e). The route one level down, stated exactly (quoted and argued)

* Rabern (arXiv 1209.3646, Thm 4.4 and Conj. 4.5, quoted): a counterexample at 9 contains an irregular critical
  graph with χ = Δ = 8, so **Borodin–Kostochka at 9 follows from: every 8-critical graph with maximum degree 8
  is regular.** In Lean we have the drop (`Drop.lean`). As we reconstruct his proof, Thm 4.4 needs beyond it a
  start vertex in no K8 (then F is not K8), which exists by Thm 4.3; neither step is in Lean.
* Haxell–Naserasr (Graphs and Combinatorics 2023, quoted from a machine reading): the same conclusion from
  "every 8-critical graph with Δ ≤ 8 is regular and, from lists of 7 colours out of 8 that are not all equal,
  colourable". Their proof takes a maximal independent set I meeting every K8, an 8-critical F in G − I, and
  ends with the forcing step of 12(b). The only 8-critical graph with Δ = 8 they know is C5[K3] (15 vertices,
  8-regular); they ask whether there is another.
* Argued here, from Gallai's theorem that a k-critical graph on at most 2k − 2 vertices is a join of two
  critical graphs (quoted from memory, to be confirmed): an 8-critical graph with maximum degree ≤ 8 other than
  K8 has **at least 15 vertices**. (In a join F1 ∨ F2 with F2 not complete, a vertex of F1 has degree at least
  k1 − 1 + k2 + 2 = 9.) So C5[K3] has the least possible order, and an irregular one, if any, has ≥ 15 vertices.

What F cannot be, from 12(b): for every admissible M on its boundary there is an 8-colouring of G − F, proper
on M, from whose lists F is not colourable. For a regular F this says: not colourable from 7-lists that the
boundary can be forced to make unequal. For the irregular F of the drop nothing more is known.

### 12(f). Where this leaves the attack

Two exact targets, either of which gives the conjecture, and neither of which is local:
1. **Cover:** every vertex of a minimum counterexample lies in a K7 (12(a)). What exists is one K7 (reported,
   not checked here). The K6 engine finds its clique where a global optimum sits; it gives no control over
   where. A version of it that finds a clique at a prescribed vertex is what is missing.
2. **Drop:** no irregular 8-critical graph with maximum degree 8 (12(e)).

## 13. Experiment E1 done: where the K6 is, what is free, and why restricting the hole does not localise (20 December, evening)

`docs/archive/WAY_FORWARD.md` proposed to make the engine local by restricting the hole. Done on the public K6 proof.

### 13(a). The K6 goes through the hole of an optimal state (Lean)

Reading `proofs/k6-free`: the hypothesis `G.CliqueFree 6` is used in exactly three places
(`Optimal.hole_degrees`, `Optimal.exists_high_two`, `next_mark`), and each time the 6-clique contains the hole
of an optimal state: a K6 that is a component of G[A + h] when the hole has five neighbours in A; a K6 inside
A + h at a reference state; the mark of an optimal state together with two adjacent common neighbours.

`proofs/k6-free-additions/holefree_patch.py` replaces the hypothesis, in a copy of the proof, by "no hole of an
optimal state lies in a 6-clique"; the proof rebuilds. Hence (`HoleK6.lean`, run 50694530915, standard axioms):

> **`exists_optimal_hole_in_K6`.** If Δ ≤ 9 and G is not 8-colourable, some 8-critical set U has an optimal
> state (h, A, R) whose hole h lies in a 6-clique.

### 13(b). The term in |A| is free (Lean)

§7 argued that the term −2|A| of the cost is never used. `pen_patch.py` replaces it by an arbitrary function
of |A|; the proof rebuilds (`HolePen.lean`, same run):

> **`exists_weighted_optimal_hole_in_K6`.** For every w : ℕ → ℤ, if Δ ≤ 9 and G is not 8-colourable, some
> 8-critical set has a state minimising 2e(A) + 2e(R) + w(|A|) whose hole lies in a 6-clique.

Consequence (argued): for every size a for which a state with |A| = a exists there is a state of minimum
e(A) + e(R) among those with |A| = a whose hole lies in a K6 (take w large off a). In particular one with |R|
maximum, where R + v is not 3-colourable for every v in A, and one with |A| maximum.

### 13(c). Why restricting the hole does not give a clique at a prescribed vertex (argued)

Let c(x) be the minimum cost of a state with hole x. At a state (x, A, R) attaining c(x), for v in A + x with
(A + x) − v 5-colourable, the state with hole v has cost c(x) + 2 d_A(x) − 2 d_{A+x}(v), which is at least c(v):

    d_{A+x}(v) ≤ d_A(x) + (c(x) − c(v)) / 2,

and the same on the other side. The proof needs d_{A+x}(v) ≤ d_A(x) for every such v, at the first state and at
every state reached by moves of equal cost. That holds when no vertex reached has smaller c, that is, on the
global minimum of c, and it fails exactly at the neighbours with smaller c. If holes are restricted to a set S,
the vertices left out that matter are those with smaller c, whatever their contact with a clique. So:

* the frontier of E1 is not a short list and is not "heavy contact with a clique" (`WAY_FORWARD.md` said it
  might be; corrected there);
* **the engine finds its clique on the set of optimal holes and nowhere else.** That set is closed under the
  two moves of the proof (to a removable vertex of A + h with six neighbours, and inside the mark).

### 13(d). What this changes

"Every vertex in a K7" (§12(a)) is still enough, but restriction does not get it. What the engine can give is:
every vertex that is an optimal hole *for some admissible cost* lies in (or next to) a clique; §13(b) shows the
admissible costs are a large family. Whether the optimal holes of that family, together, cover the graph is
open, and is the form in which the cover question should now be put.

## 14. The K7 rung: where the K6 is, why the K6 proof cannot be pushed, the first step of a 6 + 2 proof in Lean (20 December, night)

Asked to prove the rest without outside input. **K7 is not proved.** What is new is checked ground under it
and an exact account of what is missing.

### 14(a). The three forms of the K6 (Lean)

`exists_optimal_hole_in_K6` now records how the proof meets its clique (`HoleCfg`; run 50697899405): if Δ ≤ 9 and
G is not 8-colourable, some optimal state (h, A, R) has a 6-clique Q through h such that
1. h has exactly five neighbours in A (then Q is a component of G[A + h], from the proof), or
2. Q ⊆ A + h, or
3. Q consists of h, its neighbours in R (the mark) and two more vertices.

### 14(b). Why the 5 + 3 proof cannot give K7 (argued, from §2 of the manuscript of `proofs/k6-free`)

Write 8 = k + r, tight side r, slack side k. The proof ends with a lemma that finds a clique on k + 1 vertices
in the slack side. So K7 needs k = 6, r = 2. Its persistence step ("the new mark has a unique common
neighbour") excludes a second common neighbour because that would give a clique on r + 3 vertices; this is a
contradiction only if r + 3 ≥ k + 1. With k + r = 8 that forces (k, r) = (5, 3): **the argument is specific to
the split 5 + 3 and to K6.** At 6 + 2 four things fail:
1. a witness that alone supplies a colour needs 5 + 2 + 2 = 9 neighbours, which is allowed (at 5 + 3 it needs 10);
2. a second common neighbour gives only a K5, which is allowed;
3. the tight side gives an odd cycle through the hole, not a clique;
4. there is no closing lemma for six colours (the five-colour lemma is about half of that proof).

"No K7 and Δ ≤ 9 implies 8-colourable" is Reed's bound ⌈(ω + Δ + 1)/2⌉ at ω = 6, Δ = 9. To our knowledge
(from memory, not searched) the published general method reaches Δ − 3 (Cranston–Rabern, Δ ≥ 13), and Δ − 2 is
not in print for any small Δ. So this rung is past the literature, not a routine extension.

The other orientation (track cliques on the 5-side, close on the 3-side) does not help: its closing lemma would
say that a graph with no 3-colouring, removable vertices of degree at most 4 and pairwise non-adjacent
removable vertices of degree 4 contains K4, and the Moser spindle refutes that.

### 14(c). The first step of a 6 + 2 proof (Lean, ours: `proofs/k6-free-additions/Split.lean`)

For every split a + r = 8 (a ≥ 3): at an optimal state the hole lies in a clique on a + 1 vertices inside
A + h, or has at least a + 1 neighbours in A (`Opt.hole_left`). For 6 + 2 (run 50697899405, standard axioms):

> **`k7_or_seven_two`.** If Δ ≤ 9 and G is not 8-colourable, then G contains a K7, or some 8-critical set has an
> optimal (6,2) state whose hole has degree 9, with seven neighbours in the 6-colourable side A and two in
> the bipartite side R.

In a graph with no K7, at such a state: every vertex that can be made the hole, on either side, is again a
hole of type (7,2) at an optimal state or has six neighbours in A + h (`six_two_removable`, `six_two_of_high`,
`six_two_right`). With no assumption on cliques: every vertex of A + h has at most seven neighbours in A + h,
and **A + h contains a 7-critical set F through the hole in which every vertex has six or seven neighbours**
(`six_two_degIn_J_le`, `six_two_exists_crit`).

### 14(d). What a proof of K7 needs from here (argued)

A K7-free counterexample therefore contains an induced 7-critical graph F ≠ K7 with maximum degree 7, sitting
in A + h with every vertex of degree 7 in F having exactly two further neighbours, both in the bipartite side.
Three ways on:
* **Engine at r = 2:** repair points 1 to 3 of 14(b) with what a minimum counterexample adds (no K3 ∨ E6,
  forcing, identification), and prove a six-colour closing lemma. Point 4 is the long one.
* **Classification:** Haxell and Naserasr list the known 7-critical graphs with maximum degree 7 (obtained
  from K7 and from C5[K3] minus two vertices by splitting; orders up to 56) and ask whether there are others.
  If F had to be on a finite list, the rung would be a finite check. The list is not known to be complete.
* **Forcing on F**, as Haxell and Naserasr do one level down: F is not colourable from the lists left by any
  colouring of the rest that §12(b) can force. For the lists "all of 8 colours except the two of the bipartite
  side" this is clear (F needs seven colours). Whether other forced lists always colour F is the question;
  nothing is known here.

## 15. On Rabern's shoulders: his theorem is the closing lemma; the hole sits on a cycle of holes; the obstruction is a clique of exact vertices (20 December, night)

K7 is still not proved. Step 1 of §14 is done in Lean, step 4 is replaced by a published theorem, and what is
left has one form.

### 15(a). Lean (`Split.lean`, run 50700474449, standard axioms)

At an optimal (6,2) state (h, A, R) of an 8-critical set, Δ ≤ 9:
* **No K7 ⇒ the hole lies on an odd cycle C inside R + h which is a component of G[R + h], and every vertex
  of C is the hole of an optimal state with the same A and has seven neighbours in A** (`six_two_cycle`).
* **Exchange** (`six_two_exchange`): let v ∈ A have seven neighbours in A and two in R, and let u be one of
  the two. Then A − v + u is not 6-colourable, or u has at least seven more neighbours in A than in R (so u is
  an end vertex of G[R] with eight neighbours in A, if it has a neighbour in R at all).
* **With Rabern's theorem as a hypothesis** (`k7_or_exact_triangle`): G contains a K7, or at every optimal
  (6,2) state three pairwise adjacent vertices of A + h have exactly seven neighbours in A + h each.

### 15(b). The closing lemma is Rabern's theorem (quoted)

L. Rabern, *Partitioning and coloring with degree constraints* (arXiv 1202.5855, abstract): a vertex-critical
graph with χ ≥ Δ + 1 − p ≥ 4 in which the vertices of degree at least χ span no clique on more than
(χ + 1)/(p + 1) − 2 vertices is K_χ or O5. For the 7-critical set F of §14(c) (χ = 7, all degrees ≤ 7, p = 1)
the bound is 2: **if no three pairwise adjacent vertices of F have degree 7 in F, then F is a K7.** So the
six-colour closing lemma of §14(b), point 4, is not needed. A vertex of A with seven neighbours in A + h has
exactly two neighbours in R and degree 9; call it *exact*. Hence:

> **K7 at Δ = 9 follows from: at some optimal (6,2) state, the exact vertices span no triangle.**

Compared with the five-colour lemma of the K6 proof this asks less (no triangle, instead of at most one
neighbour) but of more vertices (all exact vertices, not only those that can be made the hole).
Rabern's theorem itself is not in Lean.

### 15(c). The converse, and the single form of the obstruction (quoted and argued)

Kostochka–Rabern–Stiebitz: in an optimal (3,3) partition of F, a low special vertex gives K7; otherwise the
special vertex has degree 7 and its tight clique is a K4 all of whose vertices have degree 7 in F. So **in a
K7-free counterexample every such F contains four pairwise adjacent exact vertices**, and K7 is equivalent to
excluding them at one optimal state. This is the obstruction of §11 one level down. At 8 colours, at 7, and in
the cover question of §13, what blocks is always the same thing: a clique of vertices each with exactly one
neighbour in each deleted colour class.

By Rabern's construction applied twice (argued; §11 has one application in Lean): for every vertex v and every
8-colouring of G − v there are two colour classes, one containing two neighbours of v and one containing one,
whose deletion leaves a 7-critical F through v with all degrees 6 or 7 and v of degree 6. So **every vertex
lies in a K7 or in such an F containing a K4 of exact vertices.**

### 15(d). What is known about an exact vertex (Lean and argued)

Let v ∈ A be exact. Its two neighbours in R lie in one component of G[R], at odd distance (else v could join
R, against `cross_le`). For each of them, u: A − v + u is not 6-colourable, or u is an end vertex of G[R]
with eight neighbours in A (`six_two_exchange`). If v can be made the hole, its two neighbours in R are the
two ends of a path component of G[R] with an even number of vertices (`six_two_cycle` at the state with hole v).

The witness of §14(b), point 1, when the cycle is a triangle {p, a, b} (argued): a vertex adjacent to a and b
but not p that alone supplies its colour at a can be made the hole at a; it cannot have seven neighbours in
A + a, because then its two neighbours on the bipartite side would be the two ends of one path component,
while it sees b and not p. So it has six: the exceptional witness is a removable vertex of degree six.

### 15(e). Where it stands

Lean: the hole, the cycle of holes, the 7-critical set, the exchange. Quoted: the closing lemma. Open: that
exact vertices span no triangle at some optimal state. Nothing found here excludes a K4 of exact vertices.

## 16. Rabern's theorem at seven colours is in Lean; the K7 reduction has no hypothesis left (20 December, night)

Asked to keep going after §15. Job (a) of §15(e) is done: the closing lemma is no longer quoted, it is proved.

### 16(a). Lean (`proofs/k6-free-additions/Split.lean`, 1823 lines, no `sorry`; Konigsberg `check-cvlessis-k6`, commit `5ed1d31`, run 50706628665; axioms `propext`, `Classical.choice`, `Quot.sound`)

- **`rabernSeven`**: for every finite graph G and every set F that is not 6-colourable while all its proper
  subsets are: if every vertex of F has at most seven neighbours in F and no three pairwise adjacent
  vertices of F have seven, then F is a 7-clique. This is the statement `RabernSeven G` that §15 used as a
  hypothesis.
- **`k7_or_exact_triangle'`**: if every degree is at most 9 and G is not 8-colourable, then G contains a K7,
  or some 8-critical set has at every optimal (6,2) state three pairwise adjacent vertices of A + h with
  exactly seven neighbours in A + h each. No hypothesis beyond the two stated.
- On the way: `tight_k4`, `exists_low_double_k4` (run 50702633635), `trail_step`, `low_joined`,
  `exists_low_joined` (run 50704939785), `seven_clique_or_gap`, `merge`, `gap_pair`, `gap_count`.

Each of the three pushes built at the first attempt.

### 16(b). The proof, as formalised (after Kostochka–Rabern–Stiebitz and Rabern; the Lean text is self-contained)

F is 7-critical, degrees in F are 6 (*low*) or 7 (*high*), no triangle of highs. States are for the split
3 + 3 of F: a hole, two 3-colourable sides, fewest edges inside the sides.

1. **A low hole in two 4-cliques** (`exists_low_double_k4`). The hole has at least three neighbours on each
   side. If it has exactly three on a side, they form with it a 4-clique that is closed on that side, and
   each of its vertices is the hole of an optimal state (`tight_k4`). A 4-clique has a low vertex besides
   any given one. Take a hole that is tight on one side, move to a low vertex of that clique: it is tight
   on both sides.
2. **Low vertices are joined across** (`low_joined`, `exists_low_joined`). Let y be the hole, T1 and T2 its
   triangles, b ∈ T1 low. If b has no neighbour in T2, walk: from the current low hole step into its
   triangle on the side ahead, take a low vertex there as the next hole, and turn to the other side. The
   record `Trail` keeps the set S of visited vertices and the set P of earlier holes with: S is closed in
   each side; every earlier hole has all its neighbours in S or at the current hole; every visited vertex
   is in T2 or next to an earlier hole on its own side; the hole is not adjacent to an earlier hole on the
   side ahead. Then the triangle ahead is disjoint from S (`trail_step`): if it met a visited triangle it
   would contain an earlier hole not adjacent to the current one; if it met T2, a low vertex c of T2 made
   the hole would have y in its triangle behind, hence a neighbour in T1, which the assumption on b
   forbids. So S grows by three at each step inside a finite set. Hence b has a neighbour in T2, and then
   its triangle on that side is T2.
3. **Merge** (`merge`, `gap_pair`). The seven vertices Z = y + T1 + T2: lows are adjacent to all of Z. If
   all pairs are adjacent, F = Z is a K7. Otherwise take non-adjacent u ∈ T1, w ∈ T2 (both high) and give
   the neighbours of w to u. If F − w were 6-colourable in the merged graph, F would be in G. So the
   merged graph has a 7-critical set F*. No list colouring is needed: in the merged graph a low vertex of Z
   has at most five neighbours in F − w and another high vertex of Z at most five outside two lows, so F*
   meets Z in u alone; u has at most 3 + 3 neighbours in F*, hence exactly six. F* has fewer vertices, its
   degrees are at most seven, its highs are highs of G and u is low: by induction F* is a 7-clique. So the
   outside neighbours of u and of w are three and three, disjoint, and together a 6-clique.
4. **Count** (`gap_count`). Then u has exactly four neighbours in Z, so a second vertex u′ of T1 is also
   non-adjacent to w, and step 3 applies to (u′, w). If u and u′ have the same three outside neighbours,
   each of these has seven neighbours (u, u′, two, three); otherwise each outside neighbour of w has seven
   (w, two, three, one more). Either way three pairwise adjacent highs.

The induction is on |F| over all graphs on the vertex type (`rabern_seven_aux`).

### 16(c). What this does and does not change

- The reduction of §15 is now a theorem with no outside input: **K7 at Δ = 9 follows from excluding a
  triangle of exact vertices at one optimal (6,2) state of each 8-critical set.**
- The open statement is untouched. K7 is not proved.
- Calibration (from memory, to be checked): the published clique bounds for χ = Δ at small Δ reach
  K_{Δ−3} (Cranston–Rabern, Δ ≥ 13); the external K6 proof gives K_{Δ−3} at Δ = 9; K7 is K_{Δ−2}.

### 16(d). Around an exact vertex (argued from the Lean lemmas `Opt.six_two_removable`, `Opt.six_two_cycle`)

K7-free case. Let x ∈ A + h have exactly seven neighbours in A + h and let (A + h) − x be 6-colourable.
Then x is the hole of an optimal state with the same R, and the component of x in G[R + x] is an odd
cycle. So the two neighbours of x in R are the ends of a path that is a whole component of G[R], with an
even number of vertices; every vertex of that path has degree 9, the two ends have eight neighbours in
A + h and the inner vertices seven. Three pairwise adjacent exact vertices come with three such paths
(possibly equal). This is where the next attempt starts.

### 16(e). Next

1. The open statement, from 16(d): three exact vertices in a triangle and their paths in R.
2. Cheap now, known result, not started: the same four steps for the split 4 + 4 give "a counterexample at
   Δ = 9 has four pairwise adjacent vertices of degree 9" in Lean.

## 17. After the stock-take: a correction, two more Lean lemmas, and what an engine at 6 + 2 has to deliver (20 December, evening PST)

### 17(a). Correction

In the stock-take (chat, not in this repository) "K_{Δ−3} for Δ = 10, 11, 12 within days" was called likely.
That is withdrawn. §14(b) already says why: the persistence step of the external K6 proof forbids a clique on
r + 3 vertices, which is the target clique K_{k+1} only for the split 5 + 3. At Δ = 10, 11, 12 with r = 3 the
step fails. With r chosen so that r + 3 ≥ k + 1 the method would give at best a clique on ⌊(Δ+1)/2⌋ + 1
vertices (argued, not checked step by step). So the range 10–12 for K_{Δ−3} is open and not close.

### 17(b). Lean (`Split.lean`, Konigsberg `check-cvlessis-k6`, commit `381208c`, run 50712379441, standard axioms)

- `Opt.six_two_cycle_room` (K7-free): for every vertex v of the cycle of holes and every w ∈ A,
  d_A(w) + [w ~ v] ≤ 7. So a vertex of A with seven neighbours in A is adjacent to no vertex of the cycle,
  and the seven A-neighbours of a cycle vertex have at most six neighbours in A.
- `Opt.six_two_heavy` (no assumption on cliques): a vertex y ∈ A with seven neighbours in A has exactly two
  neighbours in R, and each of them has at least seven neighbours in A.

### 17(c). The reference state at 6 + 2 needs only its first half (argued; read from §2 of the manuscript in `proofs/k6-free`)

The K6 proof fixes a reference state (J₀, R₀) in a class of states closed under its moves, takes a state
(J, R) of the class with |J ∩ R₀| largest, and shows (1) every high vertex of J lies in R₀, then (2), with the
persistence of a triangle inside a 5-clique, that a high vertex has at most one high neighbour.

At 6 + 2 the closing lemma is Rabern's theorem, which asks only for no three pairwise adjacent exact
vertices. R₀ is 2-colourable, so it contains no triangle. Hence step (1) alone would do:

> **K7 at Δ = 9 follows if, at some optimal (6,2) state, every vertex with exactly seven neighbours in A + h
> lies in the bipartite side R₀ of one fixed optimal state.**

Persistence, witnesses and permitted departures are not needed for this. Two things stand in the way.

- **(O1) Tracking.** Moves: a vertex y ∈ J that can be made the hole and has seven neighbours in J is
  exchanged with a vertex of its odd cycle. If (J, R) maximises |J ∩ R₀| and such a y is not in R₀, then no
  vertex of its cycle is in R₀: the whole odd cycle lies in J₀. Nothing here excludes that.
- **(O2) Vertices that cannot move.** Rabern's theorem (critical form) speaks of every vertex with seven
  neighbours in A + h. Only those whose removal leaves A + h 6-colourable can be made the hole. The K6 proof
  has its closing lemma in the removable form; ours is in the critical form. Either a removable form of
  Rabern's theorem at seven colours is needed, or control of the vertices that cannot move
  (`Opt.six_two_heavy` is a first fact about them).

Small facts for (O1), argued from `Opt.six_two_degIn_J_le` and `Opt.six_two_cycle`:

- If two movable exact vertices have the same path in R, they are adjacent; at most five share a path.
- If a movable exact vertex w is adjacent to a vertex of the path of a movable exact vertex x, then w ~ x.
- Leaf exchange: for y ∈ A with seven neighbours in A and a neighbour u ∈ R, either A − y + u is not
  6-colourable, or u is a leaf of G[R] with eight neighbours in A and exchanging y and u gives another
  optimal state with the same hole.

### 17(d). A three-part frame (argued; not in Lean)

For states with sides X₁, X₂ (3-colourable) and R (2-colourable) and cost the edges inside the three sides,
a hole of degree 9 has profile (4,3,2), (3,4,2) or (3,3,3): it is tight on two sides. Rabern's steps 1 and 2
run on X₁, X₂ with R fixed, "low" meaning three neighbours in R. The vertices of a tight 4-clique are then
holes by themselves, so (O2) does not arise. But step 3 fails: after merging two vertices the low vertices
keep degree 8, one too many. So this frame removes (O2) and loses the closing step.

### 17(e). Where this leaves K7

Proved (Lean): K7, or an exact triangle at every optimal (6,2) state. To prove: (O1) and (O2), or another
way to exclude the triangle. This is the whole remaining content of the K7 rung as we see it.

## 18. (O2) is settled: the obstruction to K7 consists of movable vertices, in one of two shapes (20 December, evening PST)

### 18(a). Lean (`Split.lean`, 2598 lines; Konigsberg `check-cvlessis-k6`, commit `40d56a9`, run 50715625432, standard axioms)

Steps 1 and 2 of the proof of Rabern's theorem (§16(b)) use criticality only to make vertices into holes. They
were repeated for a set F that is only *not 6-colourable* and has one vertex whose removal leaves it
6-colourable (theorems with names ending in `R`, produced from the checked text by a script; the build
confirmed them). Holes are then exactly vertices that can be removed, and the triangle condition is asked only
of such vertices.

- `exists_low_joinedR`: if no three pairwise adjacent removable vertices have seven neighbours, there are a
  vertex y of degree six and two 4-cliques meeting in y alone, all vertices of which are removable, whose
  vertices of degree six are adjacent to all the others.
- **`Opt.six_two_shapes`** (K7-free, optimal (6,2) state, J = A + h). One of:
  1. **a movable triangle:** three pairwise adjacent vertices of J with seven neighbours in J, each removable
     (J minus it is 6-colourable), hence each the hole of an optimal state (`Opt.six_two_of_high`);
  2. **a frame:** two 4-cliques Q₁, Q₂ ⊆ J meeting in a vertex y of degree six, every vertex of Q₁ ∪ Q₂
     removable, the vertices of degree six adjacent to all of Q₁ ∪ Q₂, and non-adjacent u ∈ Q₁, w ∈ Q₂ with
     seven neighbours in J each.
- **`k7_or_movable`**: Δ ≤ 9 and not 8-colourable ⇒ K7, or some 8-critical set has one of the two shapes at
  every optimal (6,2) state.

### 18(b). What this changes

(O2) of §17(c) asked for a removable form of Rabern's theorem, or control of vertices that cannot move.
Neither is needed in that form: every vertex of either shape can be moved. What the merge step of §16(b) did
for a critical set is not available here, so the frame stays as a second shape instead of being excluded.

About the frame (argued, by the degree count of `gap_pair` or by list colouring): u and w have exactly four
neighbours in Q₁ ∪ Q₂ and three in J outside it; so the seven vertices are a triangle of degree-six vertices
joined to two disjoint edges {u, u′}, {w, w′} with no edge between the two edges, and all four of u, u′, w, w′
are movable exact vertices.

### 18(c). What is left for K7

Exclude, at one optimal (6,2) state, both shapes. Every vertex involved is the hole of an optimal state or can
be removed, so the moves of §17(c) apply to all of them. (O1) is unchanged and is now the whole problem,
together with the frame.

## 19. The frame is excluded: Rabern's theorem at seven colours holds for removable vertices; the obstruction to K7 is a triangle of movable vertices (20 December, evening PST)

### 19(a). Lean (`Split.lean`; Konigsberg `check-cvlessis-k6`, commit `1f00cf1`, run 50718030322, standard axioms, no `sorry`)

- **`rabernSeven_removable`**: let F be not 6-colourable, with a vertex whose removal leaves it 6-colourable,
  and every vertex with at most seven neighbours in F. If no three pairwise adjacent vertices have seven
  neighbours in F each *and can each be removed leaving F 6-colourable*, then F contains a K7. (This is the
  candidate statement of `docs/archive/FOR_ASTRA.md` §3; it is true.)
- **`Opt.six_two_movable_triangle`** (K7-free, optimal (6,2) state): three pairwise adjacent vertices of
  A + h with exactly seven neighbours in A + h, each removable, hence each the hole of an optimal state.
- **`k7_or_movable_triangle`**: Δ ≤ 9 and not 8-colourable ⇒ K7, or some 8-critical set has such a triangle at
  every optimal (6,2) state.

The second shape of §18 (the frame) is gone.

### 19(b). How the frame is excluded (as formalised)

Frame: lows universal in the seven vertices Z, non-adjacent u ∈ Q₁, w ∈ Q₂. Induction on |F| over all graphs.

1. Merge w into u and keep only J* = (F − Z) + u. A 6-colouring of J* in the merged graph extends to F in G:
   in the merged graph a critical subset of F − w meets Z in u at most (`frame_drop`, the degree count of
   §16(b)), so nothing of Z − u obstructs (`frame_lift`). Hence J* is not 6-colourable in the merged graph.
2. J* satisfies the hypotheses again: u is removable in it and has at most 3 + 3 neighbours; the other degrees
   do not grow; and a vertex removable in J* is removable in F, by the same lift applied to F minus that
   vertex. So a triangle of removable vertices of degree seven in J* would be one in F.
3. By induction J* contains a K7 of the merged graph. If it avoids u it is a K7 of G. Otherwise the outside
   neighbours of u and of w are three and three, disjoint, and form a 6-clique (`gap_pairR`).
4. As in §16(b) a second pair (u′, w) gives a second 6-clique, and a triangle O of outside vertices each with
   seven known neighbours. New here: these are removable. One of them is, because the removable vertex u (or
   w) has only four neighbours in Z, so some outside neighbour has a colour no other neighbour of u has
   (`exists_removable_outside`); the other two follow by recolouring, since every other neighbour of the first
   is adjacent to them (`removable_of_twin`, `block_false`).

### 19(c). Where K7 stands

Proved: K7, or at every optimal (6,2) state a triangle x, y, z of exact vertices each of which is the hole of
an optimal state with the same R; each lies on its own odd cycle of holes (`Opt.six_two_cycle`).
To prove: at some optimal state there is no such triangle. (O2) is closed. What is left is (O1) of §17(c): by
the remark there it suffices that all movable exact vertices of one state lie in the bipartite side of a fixed
optimal state.

## 20. An attempt on (O1) that did not succeed, and what it shows (20 December, late evening PST)

Nothing in this section is in Lean. No new theorem.

### 20(a). Moves and degree counts alone cannot finish: the clique bundle (argued)

Movable exact vertices that share a path in R are pairwise adjacent and adjacent to both ends of the path
(§17(c)). If the path is a single edge r₁r₂, the heads together with r₁, r₂ form a clique. Take five vertices
Q = {x, y, z, r₁, r₂} forming a K5, each with exactly five further neighbours, all in a set A₀ ⊆ A whose
vertices never move. Then any two vertices of Q can be the pair in R, and in each of the ten states the other
three are a triangle of movable exact vertices. Every lemma of §§14–19 about degrees and moves holds in this
picture. So a proof of (O1) has to use colourings, as the K6 proof does with its witnesses, or it has to move
the neighbours in A₀.

What the colourings say (Hall's theorem on the lists left on Q by a colouring of A₀): for every 6-colouring of
A₀, either the free colours of all five vertices of Q lie in a set of two colours, or four of the five have
the same single free colour. Equivalently, in every 6-colouring of A₀ the five neighbourhoods N(q) ∩ A₀ share
at least four colours. With a K4 joined to Q this is a K9; without a K7 it needs a gadget that forces four
common colours non-locally. Blow-ups of the 5-cycle do not provide one (checked by hand: Q inside one or two
parts forces a K7). Whether any K7-free gadget exists is not known here.

### 20(b). The witness count misses by one (as in §14(b), now for the reduced target)

In the K6 proof a witness that uniquely supplies a colour would need 4 + 3 + 3 = 10 neighbours. At 6 + 2 the
same count is 5 + 2 + 2 = 9, which is allowed. So the claim "a witness supplies the repeated colour" is not
available, even though after §19 only the first half of the reference-state argument is needed.

### 20(c). Removable neighbours of a hole (argued)

In a 6-colouring of J − x the seven neighbours of a movable exact x show all six colours, so five of them carry
a colour no other neighbour has, and each of those five is removable in J (recolouring, as
`colOn_erase_of_unique`). So the removable part of J is large around every hole.

### 20(d). Sub-problems, in order

1. Exclude the clique bundle of 20(a) in a K7-free graph with Δ ≤ 9, or find the gadget (a finite object:
   a K7-free graph A₀ ∪ Q with the list property; a computer search is possible).
2. The same for bundles on a path with four or more vertices (heads pairwise adjacent, both adjacent to the two
   ends; moving one head into the path makes the others unremovable, §19 notes).
3. Triangles whose three vertices have three different paths.

## 21. Rabern's theorem for every odd number of colours, in Lean; the clique bundle needs eleven outside vertices (20 December, night PST)

### 21(a). Lean (`Split.lean`, 4750 lines; Konigsberg `check-cvlessis-k6`, commit `02fa7b6`, run 50734129377, standard axioms, no `sorry`)

Let `tt ≥ 3` (in Lean: `[Fact (3 ≤ tt)]`, or an explicit hypothesis in the last theorem).

- **`rabern_removable`.** F not 2tt-colourable, some vertex of F removable (F minus it is 2tt-colourable), every
  vertex with at most 2tt + 1 neighbours in F. If no tt pairwise adjacent vertices of F have 2tt + 1 neighbours
  in F each and are each removable, then F contains a clique on 2tt + 1 vertices.
- **`rabern_critical`.** F is (2tt + 1)-critical (`Crit G (tt + tt) F`), degrees in F at most 2tt + 1, no tt
  pairwise adjacent vertices of degree 2tt + 1 in F ⇒ F is a clique on 2tt + 1 vertices.
- **`bk_odd_or_high_clique`.** Every degree at most 2tt + 1 and G not 2tt-colourable ⇒ G contains K_{2tt+1} or
  tt pairwise adjacent vertices of degree 2tt + 1. This is the Borodin–Kostochka conjecture for odd maximum
  degree Δ ≥ 7 restricted to graphs whose vertices of degree Δ contain no clique on (Δ − 1)/2 vertices.
- **`k9_or_high_k4`** (the case tt = 4). Δ ≤ 9 and not 8-colourable ⇒ K9 or four pairwise adjacent vertices of
  degree nine.

Status of these statements as mathematics: `rabern_critical` and its two corollaries are the theorem of
Kostochka, Rabern and Stiebitz (after Rabern) for t ≥ 3; they are **not new**. What is new here is that they are
kernel-checked. The removable form we do not know from the literature and have not searched for it.

How it was done. The section `General` (namespace `BK9.Split.Gen`) is produced by a script from the checked
text of the proof at seven colours (§§16, 19): the numerals 3, 4, 6, 7 become tt, tt + 1, tt + tt, tt + tt + 1;
the hypothesis on three vertices becomes a hypothesis on a clique (`G.IsNClique tt T`); four passages are
rewritten by hand (where three adjacent vertices were picked from a 4-clique, the argument now takes the
(tt + 1)-clique minus one vertex; the same in `block_false` and in the lift through the merged graph). The
proof is word for word the proof of §16 and §19: low hole in two tight (tt + 1)-cliques, the walk, the merge of
two non-adjacent low vertices, induction, the count. No step used that tt = 3 except through tt ≥ 3.

What it gives at Δ = 9. In a counterexample, every 9-critical subgraph has four pairwise adjacent vertices
with nine neighbours inside it. Together with §19 there are now two kernel-checked descriptions of what a
counterexample must contain: a K4 of full-degree vertices (this section, split 8 + 0), and, if it has no K7, a
triangle of movable exact vertices at every optimal (6,2) state (§19).

### 21(b). The clique bundle of §20: three reductions (argued)

Notation as in §20(a): Q a K5, A₀ the unmoved part, N_i = N(q_i) ∩ A₀, A₀ plus any two of Q 6-colourable, A₀
plus any three not, degrees in A₀ + three of Q at most seven, all degrees at most nine, no K7.

1. **Minimal form.** Remove from A₀ every vertex that lies in no 7-critical subgraph of any A₀ + T (T a triple
   of Q). All conditions survive except that a q may be left with four neighbours in A₀ instead of five (it has
   degree at least six in its critical subgraph, two of them in T). Conversely a pendant vertex restores five.
   So a bundle exists if and only if a *minimal* one does: 4 ≤ |N_i| ≤ 5, and every a ∈ A₀ has at least six
   neighbours in some A₀ + T.
2. **At least ten outside vertices.** A 7-critical graph with maximum degree at most seven and no K7 has at least
   13 vertices. (Gallai, quoted: a k-critical graph on at most 2k − 2 vertices is the join of two critical graphs.
   In a join G₁ ∨ G₂ with χ₁ + χ₂ = 7 a vertex of G₁ has at least χ₁ − 1 + |G₂| neighbours, so |G₂| ≤ χ₂ + 1;
   there is no k-critical graph on k + 1 vertices, so G₂ is complete; likewise G₁; the join is K7.) The blow-up of
   C5 with parts 3, 2, 3, 2, 3 has 13 vertices, so the bound is attained. Each A₀ + T contains such a graph
   through all of T, hence |A₀| ≥ 10; and if |A₀| = 10 then A₀ + T is itself 7-critical for every T, so every
   vertex has six or seven neighbours in every A₀ + T. That forces, for a ∈ A₀ adjacent to k of the q's:
   k ∈ {0, 1, 4, 5}, with 6–7, 6, 4, 3–4 neighbours in A₀ respectively.
3. **The three types of colouring.** Let c be any 6-colouring of A₀ and L_i the set of colours not on N_i. No
   three of the L_i have distinct representatives. Hence exactly one of: (I) all five lists lie in one 2-set
   (every N_i shows the same four colours); (II) four lists are the same singleton and the fifth is larger;
   (III) all five lists are the same singleton. So in every 6-colouring of A₀ at least four of the N_i carry
   four common colours on at most five vertices: these sets are forced to be almost rainbow.
4. **Five twins are impossible.** If N_1 = … = N_5 = N then N is independent (an edge of N with Q is a K7) and
   each vertex of N has at most four neighbours in A₀, so in any 6-colouring of A₀ it has two admissible colours.
   Five 2-sets on six colours have a cover by three colours (a graph with six vertices and five edges has three
   independent vertices). Recolour N inside those three colours: all lists then contain the other three colours,
   and A₀ plus three of Q is 6-colourable.

### 21(c). A search for the gadget (computed)

A solver search (`research/scripts/bundle_search.py`; needs `python-sat` and `networkx`) for a *minimal*
bundle on |A₀| = n outside vertices: unknowns are the edges inside A₀ and between Q and A₀; conditions are those of
21(b)(1), all degrees at most nine, degrees at most seven in every A₀ + T, a 6-colouring of A₀ plus each pair
(encoded), no K7 and no 6-colouring of A₀ plus any triple (both added as clauses whenever a candidate violates
them). Sanity check: with the K7 ban switched off the search finds the expected gadget at n = 5 (a K8-type
configuration) and none at n = 6, 7.

- **n = 4, …, 8: no bundle** (1, 30, 49, 98, 206 candidates refuted). By 21(b)(2) this is forced for every
  n ≤ 9, so these runs confirm the encoding and add nothing.
- **n = 10** (the first size theory allows; run with the exact degree conditions of 21(b)(2)): **no bundle.** Structured search (`research/scripts/bundle_n10_patterns.py`): the forced degree pattern leaves 182 patterns of edges between Q and A₀ up to permuting Q; for each, the graph on A₀ is searched and refuted (186 to 479 candidates in the patterns logged; about 100 s in all on one core). Positive control (`research/scripts/bundle_control.py`): with three clique vertices in place of five the same code finds the blow-up of C5 with parts 3, 2, 3, 2, 3 after 292 candidates. So a bundle has at least eleven outside vertices.

Also argued for n = 10: if some A₀ + T has no three independent vertices, its complement is triangle-free with
minimum degree at least 5 on 13 vertices, hence (Häggkvist, quoted: triangle-free with minimum degree above 3n/8
is homomorphic to C5) A₀ + T contains a blow-up of C5 by cliques; the degree and K7 conditions leave only the
parts 3, 3, 2, 3, 2 and no further edge. So at n = 10 every A₀ + T is that one graph or has three independent
vertices. Not carried further by hand.

### 21(d). Where this leaves (O1)

Unchanged as a statement. The bundle is now a finite question at each size; ten outside vertices are excluded
(computed), so a bundle has at least eleven. Three structural facts (types, twins, order) are available for a
proof. It is not excluded in general and not constructed.

## 22. The clique bundle: eleven outside vertices excluded (20 December, late night PST)

Everything here is computed. No new theorem.

### 22(a). A better search

`research/scripts/bundle_flat.py` (also `empirical/bundle/` in Konigsberg). One solver instance for a given number n of
outside vertices, with three additions to §21(c):

- **Symmetry.** The 5 × n matrix of edges between Q and A₀ is required to have its rows and its columns in
  lexicographic order. Every matrix can be brought to this form by permuting rows and columns, so nothing is lost.
- **The critical parts.** For each triple T the 7-critical graph F_T inside A₀ + T has at least 13 vertices
  (§21(b)(2)), so at most n − 10 vertices of A₀ lie outside it. Variables say which; every vertex of F_T must have
  six neighbours in F_T (each q four in A₀ ∩ F_T), every vertex of A₀ lies in some F_T, and A₀ + T minus the
  excluded vertices must not be 6-colourable.
- **Cases.** Optionally the first row is fixed (the first vertex of A₀ sees exactly the first k0 clique vertices,
  k0 = 1, …, 5); the five cases cover everything.

Checks of the program: at n = 10 it reports no bundle (1462 candidates, 16 s), in agreement with the 182
patterns of §21(c), which were also re-run with a second per-pattern program (`research/scripts/bundle_general.py`; 182
refuted, 116 s) and re-counted by a second enumeration (182). Positive control: with three clique vertices in
place of five it finds the blow-up of C5 with parts 3, 2, 3, 2, 3 (1401 candidates). Both controls run again at
the start of every job on the runner.

### 22(b). n = 11: no bundle

- Whole problem in one instance (cloud session): **no bundle**, 5617 candidates refuted, 1287 s.
- The five cases on the GitHub runner (Konigsberg `check-cvlessis-k6`, commit `c2f9e36`, workflow "bundle
  search", run 50738888614): k0 = 1, 2, 3, 5 **no bundle** (3962, 1688, 290, 3967 candidates; 161, 105, 3, 768 s);
  k0 = 4 was still running when this was written (it is covered by the whole-problem run).
  *Added 21 December:* k0 = 4 finished, **no bundle** (3342 candidates, 879 s). All five cases are refuted on the
  runner, independently of the whole-problem run.

For the record: at n = 11 there are 13,904 patterns of edges between Q and A₀ up to permuting Q that pass the
type filters, against 182 at n = 10; the per-pattern method was not used there.

### 22(c). n = 12: three of five cases refuted, two undecided

Run 50738888614 (finished 21 December, 11:21 UTC):

| case | outcome | candidates | time |
|---|---|---|---|
| k0 = 1 | **no bundle** | 10,452 | 18,004 s |
| k0 = 2 | **no bundle** | 6,725 | 13,760 s |
| k0 = 3 | **no bundle** | 2,536 | 389 s |
| k0 = 4 | **not decided** (time limit) | 9,392 | 19,504 s |
| k0 = 5 | **not decided** (time limit) | 12,471 | 19,507 s |

No job printed a bundle. The two undecided cases are the ones in which some outside vertex sees four or all five
clique vertices; they say nothing either way. They have been split by the second row of the Q–A₀ matrix into 15
smaller cases (6 for k0 = 5, 9 for k0 = 4; `research/scripts/bundle_flat.py n - tlimit k0 r1`) and started again:
Konigsberg `check-cvlessis-k6`, commit `20f6b17`, run 50796189732, same limit per case.

Run 50796189732 (finished 21 December, 17:30 UTC), the two undecided cases split into 15 by the second row r1:

| k0 | r1 | outcome | candidates | time |
|---|---|---|---|---|
| 5 | 11111 | **no bundle** | 12,418 | 10,326 s |
| 5 | 11110 | **not decided** (time limit) | 8,778 | 19,509 s |
| 5 | 11100 | **no bundle** | 3,082 | 1,168 s |
| 5 | 11000 | **not decided** (time limit) | 6,658 | 19,523 s |
| 5 | 10000 | **not decided** (time limit) | 9,777 | 19,521 s |
| 5 | 00000 | no bundle (trivially) | 0 | 0 s |
| 4 | 11110 | **not decided** (time limit) | 8,515 | 19,510 s |
| 4 | 11101 | **not decided** (time limit) | 6,383 | 19,613 s |
| 4 | 11100 | **no bundle** | 2,390 | 431 s |
| 4 | 11001 | **no bundle** | 2,326 | 201 s |
| 4 | 11000 | **no bundle** | 5,462 | 15,260 s |
| 4 | 10001 | **no bundle** | 5,578 | 2,230 s |
| 4 | 10000 | **not decided** (time limit) | 7,516 | 19,539 s |
| 4 | 00001, 00000 | no bundle (trivially) | 0 | 0 s |

Nine of the 15 are refuted, six hit the time limit. No job printed a bundle. **n = 12 is not settled.** No
further runs were started: since §23 the bundle is off the road to the conjecture (it concerns only the
statement for graphs of arbitrary order).

### 22(d). What it means

A clique bundle has at least twelve outside vertices. Two sizes beyond the first possible one are now excluded
with nothing found, which is evidence that no bundle exists, not a proof: the sizes are unbounded. A proof would
remove sub-problem 1 of §20(d) only; sub-problems 2 and 3 (heads on a longer path; three different paths) stand.

## 23. An external K7 theorem at minimum order, checked on our runner (21 December, morning PST)

### 23(a). What was checked (Lean, external; verified by us)

Branch `k7-minimum` of this repository, commit `6a0f0b3` (author of the K6 proof; one commit on top of `42a11f0`;
`proofs/k7-minimum/`, 19 new modules `Seven/*.lean`, 11,135 lines, plus a frozen copy of `proofs/k6-free/BK9/`
that is byte-identical to the copy already checked).

**Theorem (`BK9.Reverse.seven_of_minimum_order`).** If a finite graph has all degrees at most nine, no K9 and no
8-colouring, and every graph with fewer vertices, degrees at most nine and no K9 is 8-colourable, then it
contains a K7.

Check: Konigsberg `check-cvlessis-k6`, commit `a59d8ef`, workflow "check external K7 proof (minimum order)", run
50839409890. The commit is fetched by hash on a clean GitHub runner (read-only token, no secrets); Lean 4.37.0,
Mathlib v4.37.0; the build succeeds (6798 jobs); the sources contain no `sorry`, `axiom`, `native_decide`,
`unsafe`, `#eval` or elaborator code (one tactic macro in the frozen K6 copy, four local notations); their audit
prints 45 theorems, all on `propext`, `Classical.choice`, `Quot.sound`; and **our own restatement in Mathlib
terms only** (`ours_k7_minimum`, in the workflow file) is proved from it with the same three axioms. By the rule
of this repository that is *proved*.

Also checked there: `BK9.Reverse.remaining`: the conjecture at Δ = 9 is equivalent to excluding a minimum-order
counterexample with largest clique 7 and one with largest clique 8.

### 23(b). What it is and is not

- It is about a counterexample with the **fewest vertices**. It is not the statement "Δ ≤ 9 and not 8-colourable
  ⇒ K7" for every graph, which is what §§14–22 aim at; that stays open, with (O1) as stated.
- For the conjecture itself the minimum-order form is all that is needed. So **on the road to BK at Δ = 9 the K7
  rung is done**, by a different route from ours.
- How minimum order is used (read from the manuscript, paraphrased): two 6-cliques that meet share five
  vertices, proved by identifying two pairs of non-adjacent vertices and colouring the smaller graph; then a
  split 5 + 3 with |H| maximal, marked 5-cliques with a credit, a density inequality, and a five-colour
  induction. The identification is the step our arbitrary-order setting does not have.

### 23(c). Consequences for the plan

1. The clique bundle and (O1) are no longer on the critical path to the conjecture. They matter for the
   arbitrary-order K7 statement only. The running n = 12 search is left to finish; no further sizes.
2. What is left for the conjecture is exactly: no minimum-order counterexample has largest clique 8, and none has
   largest clique 7. These are **exclusion** statements, a different kind from "find a bigger clique": the
   partition engine that gave K6 and K7 produces cliques and has no evident way to produce a contradiction.
3. The setting is now the one Cranston and Rabern studied (minimum counterexamples, "mules"): their results
   forbid specific joins in a minimum counterexample, and the conjecture is equivalent to "every graph with
   χ = Δ = 9 contains K3 ∨ E6". Around a K7 or K8 those results bite at once: a triangle of the clique with two
   common neighbours outside a K7 (or one outside a K8) is a K3 ∨ E6. So in a minimum counterexample no vertex
   outside a K8 sees three of its vertices, and no two vertices outside a K7 share three neighbours in it.
   (Argued from the quoted statements; whether "contains K3 ∨ E6" is excluded for the same notion of minimum as
   in 23(a) has to be checked against the paper before use.)
4. First target: **exclude largest clique 8**. A K8 at Δ = 9 has at most two outside neighbours per vertex, and
   by item 3 every outside vertex sees at most two of it; `Hall.lean` already handles colouring a clique from
   such lists. This is finite, local and rigid.

## 24. Building on the minimum-order theorem: first lemmas about 8-cliques, in Lean (21 December, morning PST)

The branch `k7-minimum` is merged (`0c48e8a`). Its hypothesis `ChildMinimal` is exactly the minimality of
Cranston and Rabern's "mules": every smaller homomorphic image of an induced subgraph with degrees at most nine
and no K9 is 8-colourable (their Lemma 2.2). So their lemmas about mules can be proved on top of it.

### 24(a). Lean (`proofs/k7-minimum-additions/Eight.lean`, 1008 lines; Konigsberg `check-cvlessis-k6`, commit `55cc26e`, run 50846648707; standard axioms, no `sorry`)

For a minimum-order counterexample G:

- **`add_edge`** (their Lemma 2.3 at k = 9). y ≠ y' in a set R, each with a neighbour outside R: either R has an
  8-colouring with different colours on y and y', or y and y' are joined to a common 7-clique inside R.
- **`no_three_over_seven`**. No three vertices are joined to the same 7-clique.
- **`no_two_over_seven`** (their Lemma 2.5 at k = 9: no E₂ ∨ K₇). No two vertices are joined to the same
  7-clique.
- **`not_seven_of_eight`**. No vertex outside an 8-clique is adjacent to seven of its vertices. Equivalently, two
  8-cliques share at most six vertices.
- **`two_low`, `two_low_same`**. If two vertices of an 8-clique have exactly one neighbour outside it each, that
  neighbour is the same vertex.

### 24(b). The proofs, as formalised

All by adding edges to G minus a set and colouring the result by minimality; nothing is contracted.

- *Three over a 7-clique W.* Vertices of W have no neighbour besides W and the three. Delete W, x₁, x₂; join y
  to the other neighbours of x₁ and x₂ (y then has at most six neighbours, so no K9 appears); colour; give x₁
  and x₂ the colour of y; the seven vertices of W take the other seven colours.
- *Two over W.* Each w ∈ W has at most one neighbour z(w) off F = W + x₁ + x₂. If two vertices of W never see
  a common colour off F, a colouring of G − F extends (Hall on W, `extend_over`). So every w has such a
  neighbour, and for w, w' with z(w) ≠ z(w') adding the edge z(w)z(w') must create a K9: z(w) and z(w') are
  joined to a 7-clique off F. Hence each z(w) has at most two neighbours in W, so there are at least four
  different z's; three of the 7-cliques sit among the at most eight neighbours of one z outside W and are
  pairwise different (by "three over a 7-clique"), which makes those eight vertices a clique: a K9.

### 24(c). Where this is on the road to "no K8"

Cranston and Rabern go on (Lemmas 2.6–2.10, Corollary 2.11) to: **a vertex outside a (k − 1)-clique of a mule
has at most one neighbour in it.** At k = 9 that is the next target; 24(a) gives the cases "seven neighbours" and
part of the tools (2.3, 2.5). Their chain uses their classification of small d₁-choosable graphs (Section 3 of
the paper), which is not in Lean.

After Corollary 2.11 an 8-clique Q of a minimum counterexample looks like this: every vertex of Q has one or two
outside neighbours, every outside neighbour sees exactly one vertex of Q, and (by `two_low_same`) at most one
vertex of Q has a single outside neighbour. Excluding that picture is **not** in the paper as far as the
statements we fetched go; it is the real content of "no K8". For it, edge addition alone cannot work (each
outside neighbour has room for one new edge, and a matching does not prevent a colour class from meeting all
eight neighbourhoods); identifications in the style of their Lemmas 2.14–2.15 are the tool to try.

Statements quoted from the paper were taken from a machine summary of the arXiv text and not compared with the
PDF line by line.

### 24(d). Added the same morning: at most three neighbours in an 8-clique (Lean)

`Eight.lean` now has 1448 lines (Konigsberg `11effaf`, run 50850889753, standard axioms, no `sorry`).

**`le_three_of_eight`.** In a minimum-order counterexample a vertex x outside an 8-clique Q is adjacent to at
most three vertices of Q.

Proof as formalised. Suppose x has at least four neighbours in Q; call them A, and B = Q − A (at least two
vertices, by `not_seven_of_eight`). A vertex of A has at most one neighbour off Q + x.

- *First form (`ext_sep`).* If two vertices a₁, a₂ of A never see a common colour off Q + x in some colouring of
  the rest, pick b₀ ∈ B and a colour s for x that is neither on the at most five other neighbours of x nor on
  the at most two outside neighbours of b₀. Then neither alternative of `k8_alternative` (Hall at Q) can hold.
  Such a colouring exists if some vertex of A has no further neighbour, or two vertices of A have different
  further neighbours u₁ ≠ u₂ (`add_edge`, and `no_two_over_seven` to rule out the 7-clique).
- *Second form (`ext_twin`).* Otherwise one vertex o is the further neighbour of every vertex of A. Some b ∈ B is
  adjacent to neither x nor o (else o with Q is a K9). Join o to the outside neighbours of b: o has at most
  5 + 2 neighbours afterwards, so no K9 appears. In the resulting colouring the colour of o is not seen by b,
  the colour s of x is not seen by a second vertex b' of B, and again neither alternative of Hall can hold.

Where four is used: x has at most five other neighbours (so s exists), and o has at most five other neighbours
(so joining it to two more vertices cannot create a K9). For three and two neighbours both counts fail by one
or two; x would have to stay in the coloured part and receive edges itself, and the K9 check then has more
cases. That is where Cranston and Rabern's proof of their Lemma 2.10 brings in their lemmas on d₁-choosable
graphs.

State of "no K8" at minimum order: an outside vertex sees at most three vertices of an 8-clique (Lean); the
literature gives at most one (their Corollary 2.11, not in Lean); the sparse picture after that is open.

### 24(e). Nine vertices miss at least three edges (Lean); why three neighbours is not yet done

`Eight.lean`, 1815 lines (Konigsberg `8b05ce1`, run 50862818707, standard axioms, no `sorry`).

- **`nine_two`.** In a minimum-order counterexample no set of nine vertices is a clique minus one or two edges.
  Three cases: one missing edge is `no_two_over_seven`; two missing edges at a common vertex v leave an 8-clique
  of which v sees six, against `le_three_of_eight` (`nine_star`); two disjoint missing edges are K₅ ∨ C₄
  (`two_pairs`): colour the rest, give each non-adjacent pair one colour (their lists have at least five colours
  each, so two different common colours exist), and the five remaining vertices keep at least five colours each.
- **`eight_cliques_inter`.** Two different 8-cliques share at most three vertices.

Use: a smaller graph obtained by deleting vertices and adding **at most two** edges has no K9, whatever the two
edges are. With `add_edge` that covers one- and two-edge constructions without a case analysis each time.

**Three neighbours (argued; not done).** For x with exactly three neighbours a₁, a₂, a₃ in the 8-clique Q, colour
G − Q − x and extend. Two things are needed: (I) two of the aᵢ see no common colour (or the configuration with a
common further neighbour o), and (II) a colour s for x, not on its six other neighbours, that some b ∈ Q − A
does not see. (II) fails exactly when the six other neighbours of x get six different colours and every one of
the five b's has two outside neighbours carrying precisely the two remaining colours. Preventing that costs up
to two added edges (one if two b's share exactly one outside neighbour; a pair at one vertex otherwise), and (I)
costs up to two more. So the construction needs up to four added edges, and the K9 check needs: *nine vertices
missing three or four edges of the shapes that arise*. `nine_two` is the first rung of that; the shape "three
missing edges forming a triangle" (three pairwise non-adjacent vertices over a 6-clique) is Cranston and
Rabern's Lemma 2.8 and is not excluded by list colouring alone. Two neighbours is the same with tighter counts.

## 25. At most one neighbour in an 8-clique, and a normal form (21 December, midday PST)

`Eight.lean`, 2871 lines (Konigsberg `check-cvlessis-k6`, commit `adb15bb`, run 50874595556; first built at
`91b4d64`, run 50872569764; standard axioms, no `sorry`, 18 theorems audited). All statements are for a
counterexample to BK at Δ = 9 with the fewest vertices (`BK9.Reverse.Minimum`).

### 25(a). Lean: `le_one_of_eight`

**A vertex outside an 8-clique Q is adjacent to at most one vertex of Q.** This is Corollary 2.11 of Cranston
and Rabern at k = 9 (known mathematics; their statement is for mules, and a minimum-order counterexample is a
mule by `Minimum.childMinimal`). The three-neighbour and two-neighbour cases that §24(e) left open are both
covered. Consequences, also in Lean: `eight_cliques_disjoint` (two different 8-cliques are disjoint) and
`low_unique` (at most one vertex of an 8-clique has exactly one neighbour outside it).

### 25(b). The proof, as formalised

Every 8-colouring of G − Q, with any admissible edges added, fails to extend to Q, so by `k8_alternative` it has
(A) a colour seen by all eight vertices of Q, or (B) seven vertices of Q that see the same two colours.

*Room.* A vertex outside Q with r neighbours in Q can gain r edges in G − Q. Let x see a, b ∈ Q. Then x has two
places. Take q ∈ Q not adjacent to x and join x to the (at most two) outside neighbours of q. **The colour of x
is then not seen by q.** Each of a, b has at most one outside neighbour besides x. Three cases:

1. *a has no other outside neighbour* (`ext_one_free`). a sees only the colour of x, which q does not see: (A)
   is impossible. In (B) a is not among the seven (it sees one colour), so b and q are; b sees the colour of x
   and q does not.
2. *a has a′, b has b′, a′ ≠ b′* (`ext_two_sep`). Choose q adjacent to neither x nor a′ and also join a′ to b′.
   A colour seen by both a and b is the colour of x. (A) is impossible. In (B), if a and b are both among the
   seven their common two colours would be one colour; otherwise q and one of a, b are among the seven.
3. *A second vertex w sees both a and b* (`ext_twins`). x and w each see at most three vertices of Q
   (`le_three_of_eight`), so two vertices q₁ ≠ q₂ of Q see neither. Join x to the outside neighbours of q₁ and w
   to those of q₂. a sees only the colours of x and w. (A) is impossible; in (B) one of a, b and one of q₁, q₂
   are among the seven.

*The enlarged graph* (`two_stars`: centres x and p, joined to sets Y₁, Y₂ of outside neighbours of q₁, q₂).
Degrees: every vertex gains at most as many edges as it has neighbours in Q (`degIn_gain_two` for a common
outside neighbour of q₁ and q₂). No 9-clique K: the new edges are all at x or p.

- Only one centre in K: K minus the centre is an 8-clique of G of which the centre sees at least six, against
  `le_three_of_eight` (`nine_star_set`).
- Both in K: Z = K − {x, p} is a 7-clique of G, x and p are adjacent, each misses at most two vertices of Z. If
  one misses none, or both miss only the same vertex y, there is again an 8-clique with a vertex that sees six of
  it. Otherwise x misses y and p misses y′ ≠ y: `nine_split`.

*`nine_split`* (list colouring). Colour G − K. x and y take a common colour α (each has at most three
neighbours outside K); p and y′ a common colour β ≠ α. Of the other five vertices of Z, those adjacent to both
x and p have at most one neighbour outside K and keep five colours; the others, at most two of them, keep three.
A set violating Hall's condition has at most five vertices, so contains none with five colours, so has at most
two vertices, each with three colours: impossible.

Compared with the plan of §24(e): no general "nine vertices missing three or four edges" lemma was needed. All
shapes that arise are of the form "7-clique plus two adjacent vertices", and one list-colouring lemma covers
them.

### 25(c). Lean: a normal form

- **`add_low_edge`.** If u ≠ v are non-adjacent and both have degree at most 8, then G + uv is again a
  minimum-order counterexample: degrees stay at most nine, a 9-clique would be nine vertices of G missing one
  edge (`nine_two`), a colouring of G + uv is one of G, and the vertex set is the same.
- **`exists_low_clique`.** Hence there is a minimum-order counterexample G′ ⊇ G on the same vertices in which
  any two vertices of degree at most 8 are adjacent (induction on the number of non-adjacent pairs).

- **`low_card_le_seven`, `exists_nearly_regular`** (added at `4bd752c`, run 50879234364). In the normal form the
  vertices of degree 8 form a clique; eight of them would be an 8-clique whose vertices each have one outside
  neighbour, against `low_unique`. So **at most seven vertices have degree 8 and all others have degree 9**
  (`eight_le_degree`: every degree is at least 8).

### 25(d). What is left for "no 8-clique", and why it is of a different kind (argued)

After 25(a) an 8-clique Q looks like this: its vertices have pairwise disjoint sets O(q) of outside neighbours,
of size two (at most one of size one). Write N for the union of the O(q) ("parts"). Every vertex of N has one
place. So the edges that can be added at N form a matching M, and for each M the graph G − Q + M has a colouring
with (A) or (B). (A) means: a transversal of the parts is monochromatic.

1. **Where extra room exists the method of 25(b) continues.** If a vertex y ∈ O(a) is adjacent to both vertices
   of another part O(q), in G or after an added edge, then q does not see the colour of y. That costs y one place
   if y already has a neighbour in O(q), and nothing if it has two. A vertex of N of degree 8 has two places. So
   configurations with edges of G between different parts, or with degree-8 vertices in N, are reducible in
   patterns: (A) is excluded when both vertices of some part dominate other parts, (B) when in addition a third
   domination avoids that part. Not formalised.
2. **With no extra room the method cannot work.** Suppose N spans no edge between different parts and all its
   vertices have degree 9. Let M be a matching on N. The pairs O(q) and M together form a graph of maximum
   degree two whose cycles alternate between the two, so it is bipartite. Take a proper 2-colouring of it with
   classes T and N − T. Then T is a transversal of the parts with no edge of M inside it, so nothing at N
   prevents T from being monochromatic: that is (A). And "T in colour a, N − T in colour b" is proper on M and
   is (B) on every seven parts. So no choice of M excludes (A) or (B). (Edges from N to vertices outside N ∪ Q
   put no condition between parts.)
3. **Replacing Q does not work either.** A graph on at most seven new vertices attached to N is 7-colourable, so
   it accepts any colouring of G − Q in which N has one colour; an 8-chromatic attachment has at least eight
   vertices, and then the graph is not smaller.

So the remaining case is: **N independent between parts, all of degree 9.** There the obstruction is a property
of all 8-colourings of G − Q (every one has a monochromatic transversal of the parts, linked by Kempe chains in
every second colour), and nothing local at Q forces or forbids it. From memory, not checked against the paper: Reed's proof for very large Δ does not remove (Δ − 1)-cliques by
a reduction either. I have not found this case treated for small Δ; that is not a literature search.

### 25(e). Status of the chain

- Lean: K6 always; K7 at minimum order; an outside vertex sees at most one vertex of an 8-clique; 8-cliques
  are pairwise disjoint; normal form with the degree-8 vertices forming a clique.
- Open: no 8-clique at minimum order (case of 25(d).2, plus the reducible patterns of 25(d).1 not written);
  no minimum-order counterexample with largest clique 7 (no route).

## 26. Six external branches of 21 December, checked on our runner

Pushed to `brianrabern/bkdb` at 08:42 PST by the collaborator, one commit each, each an independent Lean package
(Lean 4.37.0, Mathlib v4.37.0). Built at fixed commits on a clean runner: Konigsberg `5bf2bbf`, workflow
`check external proofs (21 December branches)`, run 50877599363. **All six build; axioms `propext`,
`Classical.choice`, `Quot.sound`; no `sorry`.** Source scans found tactic macros and local notations only. Their
`verify.sh` was not run. Merged into `main` later the same day (merge commits `d9b6fec` to `599786b`), each package
identical to the checked commit.

| Branch (commit) | Lean lines | Statement, as Lean has it | Conditional? |
|---|---|---|---|
| `k8-disjoint-six` (`ee194c6`) | 39,567 | Fewest vertices: every 8-clique Q has a 6-clique disjoint from Q. | no |
| `k7-edge-maximum` (`cf5cd81`) | 62,471 | Fewest vertices, then most edges: a 7-clique Q of degree-9 vertices, inside an 8-clique or with every outside vertex adjacent to at most three of Q. | no |
| `sharp-independence` (`39fe3de`) | 1,822 | D ≥ 9, maximum degree ≤ D, no K_D: n ≤ (D − 1)·α. Sharp (K_{D−1}); fails at D = 8 (C₅ with triangles). | no |
| `linear-critical-count` (`af8f898`) | 2,214 | Vertex-critical 9-chromatic, maximum degree ≤ 9: at least 5n/5304 vertex sets induce vertex-critical 8-chromatic subgraphs. | no |
| `degree-six-branching` (`ab44ed0`) | 1,961 | K₆-free, maximum degree ≤ 6, no 5-colouring: a degree-6 vertex with three degree-6 neighbours. | **yes**: a density inequality of Kostochka–Yancey is a hypothesis |
| `fractional-colouring` (`f500b6d`) | 3,075 | K₉-free, maximum degree ≤ 9: fractional chromatic number ≤ 9 − 22630/112121 ≈ 8.798. | **yes**: the conclusion of Edwards–King Lemma 7 is a hypothesis; unconditional when every vertex outside an 8-clique has at most one neighbour in it |

For (1), (2), (3) our own restatement in Mathlib terms is proved from their theorem in the same run. For (5) and
(6) the external hypothesis was printed and read; whether it matches the published statement was not checked.

**Where they sit.**

- *On the two open boxes.* `k8-disjoint-six` is a constraint on a minimum counterexample with an 8-clique, not
  an exclusion. `k7-edge-maximum` is the first structural result for largest clique 7: a 7-clique of degree-9
  vertices with at most three contacts from any outside vertex. Its normal form (most edges) contains ours
  (§25(c)); its `eight_unique_low` is our `low_unique`. Neither excludes anything yet.
- *Off the critical path, of independent interest.* The independence bound is the independence-number form of
  the conjecture for every Δ ≥ 9, unconditional. A quick web search found α > n/Δ (Albertson, Bollobás, Tucker)
  and no statement of n/(Δ − 1); that is not a literature check. The fractional bound would improve Edwards and
  King's ≈ 8.869 at Δ = 9 (their value read from a machine summary of arXiv 1206.2384).
- *Use for us.* `le_one_of_eight` (§25) is the 8-clique hypothesis of their `fractional_separated`, for a
  minimum BK9 counterexample. The 8-clique proof works with "contact sets" of the clique; with "at most one
  neighbour" these are disjoint pairs, which may shorten or extend it. Not examined.

**Literature note (from a web search this session, not read).** arXiv 2611.05423 (L. Chen, 2026) claims the
conjecture for all Δ ≥ 750 by a probabilistic argument with computer-checked numerical bounds; the earlier
thresholds it cites are 10¹⁴ (Reed) and about 5.3 × 10⁶. It does not touch small Δ.

### 26(a). Overlap found after merging: "at most one neighbour" was already there

`proofs/k8-disjoint-six/DisjointSix/Minimality.lean` contains `degIn_eight_le_one` (a vertex outside an 8-clique
has at most one neighbour in it) and `eight_disjoint`, for the child-minimal hypothesis, which is weaker than
minimum order. That commit was pushed about two hours before §25 was proved here; the branch was only read
afterwards. So `le_one_of_eight` of §25 is a second proof, not a new result for the project. It is shorter and
goes by a different route (two stars and one list-colouring lemma). **Practice from now on: fetch all remote
branches before starting a round.**

## 27. Attacks tried on the two open boxes after the merge, and why each stops (21 December, argued)

Nothing in this section is formalised. It is recorded so that these are not tried again blind.

1. **Chris's exterior problem at eight colours.** His 8-clique proof reduces to a colouring problem on G − Q with
   "rows" (the contact sets), solved for five colours because in an optimal (5,3)-partition every vertex is low
   in its own part. The same problem with eight colours and all of G − Q has every hypothesis (no solution,
   every vertex removable, effective degree at most nine) and would give a K9. But at eight colours every vertex
   is high, and the statement is then the conjecture itself; C₅ with triangles is a counterexample to the
   analogous statement at seven colours.
2. **Graphs of the same order that violate a proved structure theorem are 8-colourable.** True and usable: for
   example G minus an edge from each of two vertices of an 8-clique to its outside neighbours violates
   `low_unique`, so it is 8-colourable. But every such graph differs from G by deleted edges, and the colouring may
   be improper exactly there. What comes out is again "there is a colouring of G − Q that fails to extend, with
   such-and-such extra property". Same kind of information as edge addition.
3. **Re-pairing the contacts of an 8-clique.** For a different pairing π of the sixteen outside neighbours to
   the clique, the graph G^π has the same order, degrees and no K9. Not all G^π can be counterexamples (that
   would force fifteen of the sixteen outside neighbours into one colour in every colouring of G − Q, against
   edge addition). So some re-paired graph is 8-colourable. That gives no contradiction: G itself is one fixed
   pairing.
4. **Kempe chains.** With a perfect matching M added so that pairs + M is one 16-cycle, a colouring that fails
   to extend has one alternating class T of the cycle in a single colour α, and T lies in one (α, d)-component
   for every other colour d. Each vertex has nine neighbours for seven other colours: one unit of slack, and no
   contradiction. This is the usual reason Brooks-type chain arguments stop one colour short.
5. **Largest clique 7.** The two-star method does not lower "at most three contacts" for a 7-clique of
   degree-9 vertices: after x is joined to the three outside neighbours of a clique vertex it does not see, the
   failing pattern needs two colours on three pairs of single-place vertices, and pairs + matching is bipartite.
6. **Fractional colouring.** A fractional 8-colouring needs every independent set in its support to meet every
   8-clique, so the same transversal obstruction appears with weights; the slack available at the outside
   neighbours (2/15 − 1/8 each, from the local fractional bound) does not pay for it in the worst case. Edwards
   and King's 8.869 and the 8.798 of `proofs/fractional-colouring` are what this trade gives.

Common cause: with maximum degree nine and eight colours every vertex has exactly one unit of slack. Forcing two
non-adjacent vertices apart costs that unit at both; forcing them together costs far more (identification needs
about seven common neighbours). The partition method wins where a split of the colours makes most vertices low
in their part; near an 8-clique or a 7-clique with sparse contacts it does not.

One reformulation from §25(c), in Lean: **if the conjecture fails at Δ = 9, there is a vertex-critical
counterexample of minimum order with at most seven vertices of degree 8, pairwise adjacent, and all other
vertices of degree 9** (`exists_nearly_regular`). So it suffices to show that such a graph has at least eight
vertices of degree 8.

## 28. Both directions tried: the ladder outside an 8-clique, and the degree-8 count (21 December, afternoon PST)

### 28(a). Lean (ours, `b5af31d`, run 50903383497, 23 theorems audited)

- **`minimum_of_le`.** A spanning subgraph of a minimum-order counterexample that is not 8-colourable is again
  one. With `add_low_edge` this gives a closure rule: if G − ab − cd is not 8-colourable and a, c (and b, d) are
  non-adjacent, then G − ab − cd + ac + bd is again a minimum-order counterexample, and every structure theorem
  applies to it. Read backwards: a switch that produces a violation shows that the two deleted edges are jointly
  critical (the last two sentences are argued, two lines from the Lean lemmas).
- **`clique_meets_eight`, `seven_inside_or_disjoint`.** A clique that meets an 8-clique Q and is not inside it
  has at most three vertices. So every 4-, 5-, 6- and 7-clique is inside Q or disjoint from it.
- **`exterior_seven_or_colorable`.** For disjoint edges q₁q₂, q₃q₄ of Q: G has a 7-clique disjoint from Q, or
  G − q₁q₂ − q₃q₄ is 8-colourable. (Without a 7-clique outside Q that graph has no 7-clique at all, and a
  minimum-order counterexample has one.)

### 28(b). Direction one: the ladder outside an 8-clique (argued)

The external result is "G − Q contains a 6-clique". The rungs above it are 7, 8 and 9, and **9 would finish**:
G has no 9-clique, so "G − Q contains a 9-clique for every 8-clique Q" says there is no 8-clique.

- Each rung is the exterior form of a general statement of the same height: K6 always, K7 at minimum order,
  K8 (that is, "largest clique 7 is impossible"), K9 (the conjecture). The exterior proofs follow the general
  ones with the omitted vertex kept outside Q. So the rung "K8 outside Q" is not easier than the open box
  "largest clique 7", and the route does not avoid it.
- The machinery for the 7-rung is the external 7-clique proof (pieces of 6-cliques, marked splits, exchanges
  between states; about 11,000 lines at minimum order, 62,000 with the edge tie-break). Rerunning it with Q
  fixed is work for the agents that wrote it; nothing short was found here. What we can hand over: by
  `clique_meets_eight` the pieces of 6-cliques are either Q itself or disjoint from Q, so Q never mixes with
  the exterior pieces.
- No shortcut through a modified graph: any graph on the same or fewer vertices that forces "Q extends" has
  an 8-chromatic part on at most eight vertices, hence an 8-clique (§25(d).3); and a graph on eight vertices
  without a 7-clique is 6-colourable or is K8 minus a star, which contains K7.

### 28(c). Direction two: the degree-8 count (argued; literature from a web search)

"A vertex-critical 9-chromatic graph with maximum degree 9 and no K9 has at least eight vertices of degree 8"
is **equivalent to the conjecture at Δ = 9**, not weaker: if the conjecture holds there is no such graph, and if
it fails `exists_nearly_regular` gives one with at most seven. So it is a normal form, not a target.

- No counting lever exists in general: for eight colours the 8-regular graph C₅ with triangles is 8-critical
  with no low vertex at all. Any argument must use the number nine.
- In the normal form every local statement must be consistent with 9-regularity, so no local structure can
  force low vertices. The known global bounds point the wrong way (they bound the number of edges from below).
- Literature found: Galindo and McDonald (arXiv 2408.12693, 2024) study exactly χ = Δ = 9; their introduction
  lists as known a K5 and a K4 of degree-9 vertices, which supports (does not prove) that K6 at Δ = 9 was not in
  print then. Their results give K₃ ∨ E₆ minus four or six edges under extra hypotheses; a 7-clique gives
  K₃ ∨ E₆ minus four edges directly (a triangle through a clique vertex, the other four clique vertices and
  two outside neighbours of that vertex). Cranston and Rabern (arXiv 1305.3526) have ω(H(G)) ≥ Δ − 5 for the
  subgraph on degree-Δ vertices, which is the K4 of high vertices. The Δ ≥ 750 preprint uses the same normal
  form (minimum order, then most edges). All read from search results or machine summaries.

### 28(d). Where this leaves the chain

Unchanged: "no 8-clique" and "largest clique 7 is impossible" are open, and both directions tried here reduce
to one of them or to the conjecture. New in Lean: three small lemmas. No route found.

## 29. A stronger induction hypothesis: named colours (21 December, afternoon PST; conjecture, argued, computed)

Nothing in this section is proved in Lean. It is a proposal, with the evidence for and against.

### 29(a). Why change the hypothesis

Every reduction in §25(d) and §27 deletes part of G, colours the rest by minimality, and extends. The
hypothesis available for the rest is "Δ ≤ 9 and no K9". It lets a boundary vertex take one new *edge* and
nothing else, and an edge can only say "these two differ". The failing patterns at an 8-clique are about
which *named* colour appears where: pattern (A) is "colour a appears in every contact pair". An edge cannot
express "this vertex is not colour a". A stronger hypothesis can.

### 29(b). The statement

**Named-colours conjecture (NC).** Let G be a graph with maximum degree at most 9 and no K9. Let c be a
proper partial 8-colouring whose domain consists of vertices of degree at most 8. Then G has a proper
8-colouring φ with φ(v) ≠ c(v) for all v in the domain of c.

- c empty: the conjecture at Δ = 9. So NC implies it.
- Equivalent picture: add an 8-clique w₁ … w₈ and join w_k to every vertex with c = k. NC says the result is
  8-colourable. In it every old vertex has degree ≤ 9 and at most one neighbour among the w's, the old
  neighbours of each w_k are independent, and the w's may have any degree. So NC is the conjecture with one
  8-clique exempted from the degree bound.
- List form: L(v) = {1..8}, or {1..8} − c(v) at a vertex of degree ≤ 8. Always |L(v)| ≥ d(v) − 1: these are
  d₁-list assignments in the sense of Cranston–Rabern, of a special shape.
- NC is probably strictly stronger than the conjecture: tying a vertex to a named colour by a gadget of
  maximum degree 9 costs seven edges at the vertex (it must sit in a K9 minus an edge or a K7 ∨ E₃ with the
  palette), so an 8-clique can name colours for at most two vertices, not for arbitrarily many.

### 29(c). What is easy (argued)

1. **If c extends to a proper 8-colouring ĉ of G, NC holds for (G, c):** take φ = σ ∘ ĉ with σ a permutation
   of the colours without fixed points. NC has content only when c does not extend.
2. **d₁-reducibility is inherited.** If H is an induced subgraph of G that is d₁-choosable, a solution on
   G − H (c restricted) extends to H: a vertex v of H has a list of size ≥ d_G(v) − 1 and loses at most
   d_G(v) − d_H(v) colours. So a minimum counterexample to NC has no induced d₁-choosable subgraph. The
   Cranston–Rabern catalogue of excluded joins applies unchanged.
3. **Absorption.** Let S be a set of vertices and ψ a proper colouring of G[S] with ψ ≠ c on S. Suppose
   (i) every x outside S with a neighbour in S has all its S-neighbours of one ψ-colour k(x), and c(x) is
   undefined or equals k(x); (ii) for each colour k, the outside vertices with c = k or k(x) = k are pairwise
   non-adjacent. Put c′ = c on G − S, extended by x ↦ k(x). Then (G − S, c′) is an instance (each such x has
   degree ≤ 8 in G − S), and a solution of it together with ψ is a solution of (G, c).
4. **An 8-clique with non-adjacent contact pairs is absorbed.** Take S = Q with every outside vertex having
   at most one neighbour in Q, and ψ any bijection Q → {1..8}. Condition (i) holds automatically if no contact
   is in the domain of c. Condition (ii) asks only that the two contacts of each q are non-adjacent. Cross
   edges between different pairs are allowed. This is exactly the case in which §25(d) shows that no added
   matching works.
5. Applied to S = {v}: in a minimum counterexample to NC with c empty near v, the neighbourhood of v is not
   independent. (Known for the conjecture; shown only to illustrate that absorption generalises
   "identify non-adjacent vertices".)

### 29(d). Where it is sharp (computed, exact; `research/named_colours/nc_search.py`)

- **More than one forbidden colour fails**, even within the slack 9 − d(v): a centre joined to eight leaves,
  leaf j allowed only colour j. Maximum degree 8, each leaf has degree 1 and seven forbidden colours, the
  forbidden classes are independent, and there is no colouring.
- **Non-independent classes fail**: forbid colour 1 at every vertex of the 15-vertex 8-regular graph
  (5-cycle of triangles, χ = 8). That asks for a 7-colouring.

So "one named colour per low vertex, classes independent" is the limit of this shape.

### 29(e). Search for a counterexample (computed)

For a fixed graph, "every admissible c has a solution" is decided exactly by a two-solver loop (one proposes
c, the other answers with φ; each φ becomes a clause on c). Graphs: disjoint units (K8; K9 minus an edge,
whose two ends are forced equal; K7 ∨ E₃, whose three outer vertices are forced equal) joined by random edges
up to degree 9, with and without the restriction "at most one edge from a vertex to another unit"; and two
blow-ups of C₅. Time limit 30 s per graph.

| Run | Graphs | Orders | Holds for every c | Undecided in time | Counterexample |
| --- | --- | --- | --- | --- | --- |
| necklaces of 2–5 K8, K9 − e mixes, C₅ blow-ups | 132 | 15–40 | 125 | 7 | 0 |
| gadget mixes with K7 ∨ E₃ and K9 − e | 126 | 17–27 | 125 | 1 | 0 |

About 45 graphs are in both runs. A first test of 7 hand-made graphs (K9 − e, C₅ of triangles, two and three
8-cliques joined by matchings) also holds.

Variant "classes of c induce a matching" (it would absorb every 8-clique, also those with adjacent contact
pairs): 99 of 130 graphs hold, 31 undecided, no counterexample.

Weight of this evidence: low. The graphs are small and random; a counterexample, if one exists, is likely a
designed graph.

Provenance: the first run used an earlier version of the script with the same graph generator and the same
loop (I stopped it 12 jobs short of its list); the second run used the committed file (sha256 `9dd85992…`).

### 29(f). What it costs

NC must be proved for all (G, c), not only for c empty. After one 8-clique has been absorbed its contacts
carry forbidden colours, and the next 8-clique Q′ is absorbable only if the contacts it shares with the
palette are consistent: each q′ sees at most one forbidden colour among its contacts, and different q′ see
different ones. So the hard case becomes two 8-cliques that share contacts in a pattern that is not a partial
matching, or a contact pair that is adjacent. That is a different wall from §27's, and it is a statement
about pairs of 8-cliques, where §24–25 already have tools (`eight_cliques_disjoint`, the clique-bundle
search). Whether it is lower is not known.

### 29(g). Tests proposed, in order

1. Try to refute NC with designed graphs (many forced equalities, χ = 8, Δ = 9).
2. Prove NC for K6-free graphs by rerunning the exchange proof of `proofs/k6-free` with the forbidden colour
   of a vertex treated as an extra neighbour that never moves. A low vertex has degree ≤ 8, so with the
   extra neighbour every degree count in that proof has the same bound 9. If the proof does not survive,
   that says where NC is false or where the method needs the plain hypothesis.
3. Under NC for smaller graphs, list the 8-cliques of a minimum counterexample that are not absorbable.

## 30. Named colours, second round: absorption in Lean, small orders, Rabern's tools (21 December, evening PST)

### 30(a). Proved in Lean (conditional on the hypothesis; `proofs/k7-minimum-additions/Named.lean`)

`NamedBelow n` is the statement of §29(b) for graphs with fewer than n vertices. `MatchedBelow n` is the
variant in which two adjacent vertices may have the same forbidden colour, as long as no vertex has two
neighbours with its own forbidden colour. Neither is proved. Proved from them:

| Theorem | Statement |
| --- | --- |
| `statement_of_named` | `(∀ n, NamedBelow n) → Statement` (no forbidden colours). |
| `named_of_matched` | `MatchedBelow n → NamedBelow n`. |
| `absorb_eight` | `NamedBelow (card V)`, Δ ≤ 9, no K9, an 8-clique Q such that every outside vertex has at most one neighbour in Q and no vertex of Q has two adjacent outside neighbours ⇒ G is 8-colourable. |
| `adjacent_contacts` | `Minimum G` and `NamedBelow (card V)` ⇒ every 8-clique has a vertex whose two outside neighbours are adjacent. |
| `absorb_eight_matched` | as `absorb_eight` with `MatchedBelow` and without the condition on adjacent outside neighbours. |
| `no_eight_of_matched` | `Minimum G` and `MatchedBelow (card V)` ⇒ `G.CliqueFree 8`. |

Konigsberg `check-cvlessis-k6` at `13b882b`, run 50920860160: builds on `proofs/k7-minimum` with `Eight.lean`;
7 theorems audited, axioms `propext`, `Classical.choice`, `Quot.sound`, no `sorry`.

What this is and is not. It is the step of §29(c)4 with every detail checked: the instance left after
removing Q (names on Q, each name forbidden at the outside neighbours of its vertex) is a legal instance one
order down, and its solutions extend. `adjacent_contacts` uses `le_one_of_eight` for the first condition. It is
not a proof that a minimum counterexample to the conjecture has no 8-clique: the hypothesis is unproved, and
an induction proving it would have to treat instances that already carry forbidden colours.

The case left by `adjacent_contacts` is a triangle q, x, y with q in Q and x, y outside. A forbidden colour
cannot be put on both x and y under NC because they are adjacent, and each of them has only one unit of
slack. The matched variant is exactly the weakening that allows it, and under it the 8-clique case
disappears (`no_eight_of_matched`).

### 30(b). No counterexample on few vertices (computed, exhaustive; `research/named_colours/nc_small.py`)

A counterexample with the fewest vertices has d(v) + [c(v) defined] ≥ 8 at every vertex (delete v, solve,
colour v last). All instances with that property on n vertices were searched: one SAT solver holds the unknown
graph and forbidden colours, a second colours each candidate, and each colouring becomes a clause. The search
ending with the first solver unsatisfiable means that no such instance exists.

| Statement | n = 8 | 9 | 10 | 11 | 12 |
| --- | --- | --- | --- | --- | --- |
| NC (independent classes) | none | none | none | none (6,399 colourings, 90 s) | not finished (stopped after 30 min) |
| matched variant | none | none | none | not finished (stopped after 30 min) | not run |

So NC has no counterexample with at most 11 vertices, and the matched variant none with at most 10.
These orders are small: with the palette clique added the graphs have at most 20 vertices. No independent
checker was run on the unsatisfiability answers. Control: with the condition on classes removed the same
script finds the expected counterexamples at once (K8, and K9 minus an edge, with one colour forbidden
everywhere).

### 30(c). Rabern's tools on named colours

1. **Brooks' theorem with named colours (argued; checked by computation on small graphs).** Let H be
   connected, P a palette of r ≥ 3 colours, lists L(v) = P or P − c(v) with c a proper partial colouring, and
   |L(v)| ≥ d(v) for all v. Then H is L-colourable unless H is K_{r+1} with all lists equal to P. Argument: by
   the theorem of Borodin and of Erdős–Rubin–Taylor a non-colourable such H is a Gallai tree with |L(v)| = d(v)
   and lists that are disjoint unions of one colour set per block. In an end block the vertices that are not
   cut vertices all have the same list. If that list is P the block is K_{r+1} and is all of H. If it is
   P − k, two adjacent such vertices would both have k forbidden, so the block has one such vertex, is a K2,
   and r − 1 = 1. Computed: all connected graphs on at most 6 vertices, r = 3, 4, 5 (8,055, 22,156 and 27,475
   labelled graphs), every admissible c: the only obstruction is K_{r+1} with no forbidden colour. For r = 2
   there are others (paths whose ends are forced to different colours), as the argument predicts.
2. **The partition method survives for parts of at least three colours (argued).** Split the eight names into
   C₁ ∪ C₂ and choose a partition V = V₁ ∪ V₂ minimising the number of edges inside the parts plus the number
   of vertices v with c(v) in the colour set of their own part. Then every v has at most |Cᵢ| neighbours in
   its part, counting a forbidden colour of that part as a neighbour, because d(v) + [c(v) defined] ≤ 9. By
   item 1 each part is colourable from its names unless it has a K_{|Cᵢ|+1} component without forbidden
   colours of that part: the same obstructions as without c, or fewer.
3. **Consequence: NC holds for K5-free graphs (argued).** Take |C₁| = |C₂| = 4. This is Borodin and
   Kostochka's 1977 bound carried over. The steps from K5 to K6 are Mozhan's and Rabern's refinements of the
   same partition, which is where `Split.lean` (4,750 lines) and `proofs/k6-free` (10,693 lines) would have
   to be redone with a vertex's forbidden colour counted as a neighbour that never moves.
4. **d₁-reducibility** is inherited (§29(c)2).
5. **What does not carry over without new work.** (i) The mule lemmas proved by adding edges, among them "at
   most one neighbour in an 8-clique" for a minimum counterexample to NC itself: an added edge may join two
   vertices with the same forbidden colour. (ii) In `proofs/k6-free`, `tight_clique` is Brooks' theorem and
   needs item 1 in Lean; the matching theorem (`MatchingTheorem`) constrains only removable vertices, so
   palette vertices of high degree are allowed there as long as they are not removable.

### 30(d). Where this stands

- The idea has passed its first tests: the absorption step is checked in Lean, there is no small
  counterexample, and Rabern's partition method and d₁-reducibility apply to it.
- It has not produced a proof of anything unconditional. The two open boxes of §28 are unchanged.
- Next targets, in order: (1) item 1 of §30(c) in Lean (degree-choosability for these lists), which every
  later step needs; (2) "at most one neighbour in an 8-clique" for a minimum counterexample to NC;
  (3) decide between NC and the matched variant: the matched variant removes 8-cliques outright but has
  less evidence; (4) the exhaustive search at 12 and 13 vertices.

## 31. Brooks' theorem with named forbidden colours, and named colours for K5-free graphs, in Lean (21 December, late evening PST)

Two unconditional theorems. They are the first results about the named-colours statement itself, not about
what it would imply.

### 31(a). `named_brooks` (`proofs/k7-minimum-additions/NamedBrooks.lean`, 318 lines)

Let B be a connected set of vertices, P a palette of at least three colours, and L a list assignment with
L(v) = P − c(v) for v in a set D and L(v) = P otherwise, where adjacent vertices of D have different colours
removed and every list is at least as long as the degree in B. Then B is colourable from the lists, or B is a
clique on |P| + 1 vertices all of whose lists are P.

This is §30(c)1, which was argued from the Borodin / Erdős–Rubin–Taylor characterisation. The Lean proof does
not go through Gallai trees. It uses the greedy lemmas already in `BK9/Brooks.lean` and one new idea:

1. If removing a vertex y leaves B connected, then L(y) ⊆ L(u) for every neighbour u (`listCol_of_diff`).
2. Suppose B has a cut vertex. Take a separation (a union S of components of B − w, not all of them) with S
   as small as possible. Then no vertex of S is a cut vertex of B. By step 1 and the shape of the lists, every
   list on S ∪ {w} is the whole palette. Colour S ∪ {w} and B − S separately (both are possible greedily
   because w has spare colours in each), then exchange two colours on S ∪ {w} so that the two colourings
   agree at w. The exchange is legal because no list on that side has a colour removed
   (`listCol_of_sep`, by induction on |S|).
3. If B has no cut vertex, step 1 gives equal lists along every edge, so no list has a colour removed, and
   Brooks' theorem (`brooks_set`) finishes.

The general statement behind it (`listCol_or_full`) needs only: lists inside P, each of size at least 2 and
at least the degree, and "if L(u) ≠ P and v is adjacent to u then L(v) is not contained in L(u)".

### 31(b). `named_of_cliqueFree_five` (`NamedFive.lean`, 298 lines)

If G has maximum degree at most 9 and no 5-clique, D is a set of vertices of degree at most 8 and c is a
proper colouring of D with eight colours, then G has a proper 8-colouring that differs from c on D.

Proof as in §30(c)2–3: split the colours into {0,…,3} and {4,…,7}; take a partition of the vertices
minimising twice the edges inside the parts plus twice the number of vertices whose forbidden colour lies in
the palette of their own part (`cost`, `cost_move`, `opt_le`); every vertex then has at most as many
neighbours in its part as its list there is long (`lack_le`); each part is colourable from its lists by
`named_brooks` applied to a smallest uncolourable subset (`listCol_named`), since the only obstruction is a
5-clique.

Konigsberg `check-cvlessis-k6` at `3561774`, run 50927959707: `Seven.NamedBrooks` (3 theorems audited) and
`Seven.NamedFive` (2 theorems audited), axioms `propext`, `Classical.choice`, `Quot.sound`, no `sorry`. Both
files built at the first attempt.

### 31(c). What this is worth

- It is the Borodin–Kostochka 1977 bound (a 5-clique) for the stronger statement. The plain conjecture is at a
  6-clique in general and a 7-clique at minimum order, so this is two rungs behind on a harder ladder.
- It shows the ladder can be climbed with the existing tools: nothing in the proof used that c is empty
  except through `named_brooks`, which has the same obstruction as Brooks' theorem.
- Next rung: a 6-clique. That is `proofs/k6-free` (10,693 lines) with `Crit.clique_of_degIn_le` replaced by
  `named_brooks` and every degree count taken with the forbidden colour as a fixed neighbour, or Rabern's
  theorem (`Split.lean`, 4,750 lines) the same way.

### 31(d). A caution on the matched variant (argued, by hand)

For lists in which two adjacent vertices may have the same colour removed, Brooks' theorem fails at palette
size 3: take two triangles x u v and y u′ v′ joined by the edge x y, with colour 3 removed at u, v, u′, v′.
Then x and y are both forced to colour 3. At palette size 4 or more the end-block argument of §30(c)1 still
gives only the clique. So for the matched variant the partition must use parts of at least four colours:
4 + 4 works, 5 + 3 (the split used for the 6-clique) does not without more care. `named_brooks` is proved
only for the plain variant.

## 32. Where the named-colours line leads, and where it stops (21 December, night PST)

### 32(a). One more theorem: a 5-clique outside an 8-clique, at every order (Lean)

`exterior_five` (`proofs/k7-minimum-additions/NamedExterior.lean`): let G have maximum degree at most 9 and
not be 8-colourable, and let Q be an 8-clique such that every outside vertex has at most one neighbour in Q
and no vertex of Q has two adjacent outside neighbours. Then G has a 5-clique disjoint from Q. No minimality.
`exterior_five_minimum` drops the first condition for a minimum counterexample. Konigsberg `cacd121`, run
50930716486, 2 theorems audited, standard axioms.

It is weaker than `disjoint_six_of_minimum_order` where both apply (that theorem gives a 6-clique, at minimum
order, with no condition on the outside neighbours). Its use is to make the next point exact.

### 32(b). The named-colours ladder is the exterior ladder (argued; the step is `exterior_five`'s proof)

"The named-colours statement holds for graphs with no k-clique" implies, by the proof of `exterior_five` with 5
replaced by k: every 8-clique Q as above has a k-clique outside it. And for the instance that an 8-clique
produces (the rest of the graph, each name forbidden at the two outside neighbours of its vertex), the palette
is Q itself and the instance is G. So on the instances that matter for an 8-clique, the named-colours ladder
*is* the ladder of §28(b):

| Rung k | Named colours for graphs with no k-clique | Outside every 8-clique |
| --- | --- | --- |
| 5 | Lean (`named_of_cliqueFree_five`) | Lean, every order (`exterior_five`) |
| 6 | open in general | Lean at minimum order (`disjoint_six_of_minimum_order`, 39,567 lines) |
| 7 | open | open (target T7 of the brief) |
| 8 | contains "largest clique 7 is impossible" | the exterior form of the same |
| 9 | the whole statement | "no 8-clique" |

The top two rungs are the two open boxes. Named colours do not go around them.

### 32(c). Why rung 6 is not a port of the top level only (checked against the source; negative)

The 6-clique proof has a top level (`Partition.lean`, `Reference.lean`, 1,229 lines) and a deep lemma
(`MatchingTheorem`, from about 8,000 lines on hypergraph families): a set J that is not 5-colourable, in which
every removable vertex has at most 6 neighbours in J and the removable vertices with exactly 6 have at most
one such neighbour each, contains a 6-clique. For named colours a forbidden colour has to count as one
neighbour of its vertex. I tried to feed the deep lemma an auxiliary graph in which the names are vertices:

- one vertex per name: it may itself be removable, and its degree is 4 plus the number of vertices of J
  forbidden that name, which is unbounded;
- two twin vertices per name (a complete 5-partite palette with parts of size 2, so that no palette vertex is
  removable): every vertex with a forbidden colour gains two neighbours, and the bound 6 fails;
- any other encoding gives a vertex with a forbidden colour exactly one enforcing neighbour, and that
  neighbour is removable with large degree or its removal must not relax the constraint, which redundancy
  (two enforcers) would need.

So the deep lemma cannot be used as it stands. The general rung 6 needs a list version of it. When each name
is forbidden at most twice (the 8-clique case) the name vertices have degree at most 6, but four of them are
mutually adjacent and may all be removable with degree 6, which breaks the "at most one such neighbour"
hypothesis; that is consistent with the length of `k8-disjoint-six`.

### 32(d). Why absorption does not remove the 8-clique box (argued)

In a minimum counterexample to the named-colours statement, an 8-clique Q of G can be absorbed (§29(c)3) only
if no vertex of Q has two outside neighbours that already carry two different forbidden colours. After one
8-clique has been absorbed, a second one that shares outside neighbours with it in such a pattern cannot be.
So the statement "named colours reduce to graphs with no 8-clique" is not available by absorption, and the
8-clique difficulty returns as pairs of 8-cliques linked through common outside neighbours.

### 32(e). Verdict

- Kept: `named_brooks`, `named_of_cliqueFree_five`, `exterior_five`, the conditional absorption theorems, the
  exhaustive search. They are correct and reusable.
- The line does not lead to a proof of the conjecture. Its ceiling is rung 7 (T7), by the exchange machinery
  with an 8-clique held fixed, and after that the same two boxes.
- It should stop here unless someone wants T7 for its own sake.

## 33. What remains to be proved; the one-degree-down argument, restated and tested (21 December, 16:40 PST by the clock)

Asked: think outside the lines tried so far, argue by contradiction, and say exactly what is left to prove.

**Correction of dates.** The times on §29–§32 and on the four STATUS entries marked "2026-12-22 UTC" were
estimates, not clock readings, and run several hours ahead. All of that work was done on 21 December before
16:07 PST.

### (a) What is left, in the usual frame

G a counterexample of minimum order (maximum degree ≤ 9, no 9-clique, not 8-colourable). In Lean: G has a
7-clique; every vertex outside an 8-clique has at most one neighbour in it; distinct 8-cliques are disjoint.
Left: (A) G has no 8-clique (`Excludes 8`); (B) if G has no 8-clique it has no 7-clique (`Excludes 7`).
Nothing new on either here.

### (b) The argument by contradiction one degree down. NOT new: already in §12–14 and in the literature

I rederived the following this round and only then found it in our own record (§12–14, `WAY_FORWARD.md` §3,
claims `drop-one-level-lean`, `trap-D8star`) and in the sources quoted there (Rabern, arXiv 1209.3646, Thm 4.4
and Conj. 4.5; Haxell–Naserasr 2023). It is restated because it answers the question in one line.

Take any vertex v and any 8-colouring of G − v. Pick a colour i and move into class i every vertex that has no
neighbour of colour i. Class i is now a maximal independent set I of G (v has a neighbour in it, or v could be
coloured i). Every vertex of H = G − I lost a neighbour, so H has maximum degree ≤ 8. H is not 7-colourable (I
would be the eighth colour), and H − v is. So H contains a set K ∋ v that is 8-critical with all degrees 7 or 8.
If v is in an 8-clique Q, choose i among the 7 colours used on Q − v; then K ≠ Q, and since 8-cliques through v
are unique (Lean), K is not an 8-clique at all. If the colour i is chosen so that v has two neighbours of
colour i, or if v has degree 8, then v has degree 7 in K, so K is not regular.

So: **every vertex of a minimum counterexample lies in an 8-critical subgraph K with maximum degree 8 that is
not complete, with every vertex of K having a neighbour outside K; and BK at 9 follows from "the only
8-critical graphs with maximum degree ≤ 8 are K8 and C5[K3]"** (Rabern's weaker sufficient form: "every
8-critical graph with maximum degree 8 is regular"). The second half needs C5[K3] excluded from G, see (c).
The classification is open, is at least as strong as the conjecture, and is recorded as a trap
(`trap-D8star`). That verdict stands. What is added below is evidence and two small orders.

### (c) C5[K3] cannot sit in a minimum counterexample (argued; computed)

Statement: let X be 15 vertices of G (as above, minimum order) such that G[X] contains C5[K3] on all of X.
Then G is 8-colourable. So no such X exists.

Proof. Colour classes inside X have at most 2 vertices, so a colouring of X is 7 non-adjacent pairs and one
single vertex, matched to the 8 colours. Each vertex of X has at most one neighbour outside X. Fix an
8-colouring of G − X; vertex x is forbidden the colour c(x) of its outside neighbour, if it has one.
Hall's condition can fail in two ways only: (i) the single vertex w has a forbidden colour and every pair
contains a vertex with that same forbidden colour; (ii) all 7 pairs forbid the same two colours p ≠ q.
If c is defined on all of X and not constant: some vertex w has fewer than 9 vertices sharing its forbidden
colour (two classes of size ≥ 9 do not fit in 15), so the set of vertices with another forbidden colour has
≥ 7 members and is not a clique of C5[K3] (cliques have ≤ 6 vertices); it contains a non-adjacent pair, any
one non-adjacent pair extends to 7 pairs covering X − w, and (i) fails. If (ii) then holds, 14 vertices carry
p or q, seven each, and w a third colour; take a new single vertex of colour p and pair w with a non-adjacent
vertex of colour q (or the reverse); (i) and (ii) both fail. If some vertex has no outside neighbour, or G[X]
has extra edges (their ends then have no outside neighbour), take such a vertex as w: (i) cannot hold, and
(ii) is avoided in the same way. So the colouring extends unless G[X] is exactly C5[K3], every vertex of X has
one outside neighbour, and all 15 outside neighbours have the same colour — in every 8-colouring of G − X. The
outside neighbours are then pairwise non-adjacent and at least two (one vertex has at most 9 neighbours). Join
two of them, x and y, by a new edge in G − X: degrees stay ≤ 9, and a 9-clique would give an 8-clique of G with
an outside vertex adjacent to 7 of it, against `le_one_of_eight`. The smaller graph is 8-colourable by
minimality, with x and y coloured differently. Contradiction. ∎

Computed (`research/eight_mules/m8_lists.py`, 3 s, linked computer; two SAT solvers, the outer one over all
forbidden-colour maps up to renaming colours): no uncolourable map in any of: the induced copy with a
non-constant map (1 case); one vertex without outside neighbour (15); one extra edge (45); two extra edges
(765); 400 random sets of 3 to 7 extra edges. The same property is the hypothesis of Haxell–Naserasr for the
graph they know; Cranston–Rabern's claw-free paper (arXiv 1206.1269, Lemma 5.4 and Claim 4, by a machine
reading) treats thickenings of C5 inside claw-free graphs. I do not claim the statement is new.

### (d) Small orders and one family (computed, with two quoted theorems)

"Mule" below: an 8-critical graph with maximum degree ≤ 8 other than K8.

| Order | Result | How |
| --- | --- | --- |
| ≤ 14 | no mule | argued in §12 from Gallai's join theorem (quoted). Direct search agrees for 9, 10, 11 (none; 12 not finished in 300 s) |
| 15, independence number 2 | only C5[K3] | the complement is triangle-free with minimum degree ≥ 6 = 2n/5: bipartite (then an 8-clique) or the balanced blow-up of C5 (Andrásfai–Erdős–Sós with its equality case, quoted from memory) |
| 15, independence number ≥ 3 | none | argued: minus an independent triple the graph needs 7 colours on 12 vertices, so by Gallai and degree ≤ 8 it holds K7 or C5 ∨ K4; C5 ∨ K4 is impossible at order 15 by counting edges (6 other vertices need ≥ 12 edges to the 5-cycle, which can take 10). Then computed with the triple and the K7 fixed: none (`mule8_n15.py`, 803 colourings, 15 s) |
| 16, containing C5 ∨ K4 | none | computed (`mule8_fixed.py 16 W`, 72 colourings) |
| 16, containing K7 | see STATUS | computed, same script, mode K7 |
| 16, neither | open | independence number is then exactly 3 and every maximal independent triple leaves a 13-vertex 7-critical graph with maximum degree 7 |
| circulants of degree 8, orders 10 to 48 | only C15(1,4,5,6) = C5[K3] | computed (`circulants.py`): 8,451 connected circulants up to multiplier, test "not 7-colourable and no 8-clique"; 5 s |

So **C5[K3] is the only mule on at most 15 vertices** (given the two quoted theorems), and an irregular mule,
which is what a counterexample must contain, has at least 16 vertices. Blow-ups of odd cycles and of cycle
powers give no second example either (argued: for cliques of sizes a_i around C_{2t+1} with every three
consecutive sizes summing to ≤ 9, the vertex count is ≤ 3(2t+1) while 8 colours need > 7t vertices, so t = 2
and all sizes are 3).

### (e) Where this leaves the route

Unchanged in kind: BK at 9 ⇐ classification of mules, which nobody knows how to prove. Changed in detail:
the known mule is excluded from G with a short proof; orders ≤ 15 are settled; order 16 is two computations
and one open case away. The step that would matter is a reason why a mule K inside G − I, every vertex of
which has a neighbour in the independent set I, must be regular or must not exist. Not checked: UNSAT answers
have no independent proof check; Gallai's and Andrásfai–Erdős–Sós's theorems are quoted from memory.

## 34. Why no argument by contradiction has closed, and a test every new argument must pass (21 December, 17:10 PST)

Asked: we believe the statement, so a contradiction exists; why can it not be found; what would unlock it.

**(a) Status of the premise.** The statement is a conjecture (1977). It is proved for maximum degree ≥ 10^14
(Reed) and for some classes (claw-free). "A contradiction exists" would follow from its truth, but gives no
bound on the length or the kind of the derivation. Every attempt in this file is already an argument by
contradiction from a minimum counterexample.

**(b) The test (argued).** At lower degree the same hypotheses are satisfiable:

| Degree | Graph needing as many colours as its maximum degree | Largest clique |
| --- | --- | --- |
| 8 | C5[K3], 15 vertices | 6 = degree − 2 |
| 7 | C5 with cliques of sizes 3, 2, 3, 2, 3, 13 vertices | 6 = degree − 1 |
| 5 | C5[K2], 10 vertices | 4 = degree − 1 |

So the analogue of `Excludes 7` ("no clique of size degree − 2 unless one of size degree − 1") is false at
degree 8, and the analogue of `Excludes 8` ("no clique of size degree − 1") is false at degrees 7 and 5.
**Any proof of either box must use a step that is true at 9 and false at 8 or 7.** An argument whose steps
all go through with 9 replaced by 8 (colours 8 by 7) has a hole. Test: run it on the graphs in the table.

What our methods are, by this test. Partitions into parts coloured by Brooks' theorem (8 = 4 + 4 or 5 + 3;
at degree 8: 7 = 4 + 3) work the same at 8 and 9. They give a clique of size degree − 3 at every order and
degree − 2 at minimum order (K6, K7 here), which is also what C5[K3] has at degree 8, and what Reed's
conjectured bound ⌈(ω + Δ + 1)/2⌉ gives at degree 9 (it yields 9 for ω = 7 and 8, so it says nothing about
the two boxes). Named colours and the descent are uniform in the same sense. That agrees with the record of
Chris's agents: K6 in hour 3, K7 in hour 10, nothing in the 48 hours after.

*Correction (21 December, 19:20 PST).* As first written this paragraph also called exchange and absorption at
an 8-clique uniform. That is wrong. `le_one_of_eight` is false one level down: in the 13-vertex graph of
degree 7 above, a vertex outside the 6-clique has three neighbours in it. Its proof uses the size of the clique
against the number of contacts (two vertices of Q that see neither x nor w), which is a count that holds at 9
and fails at 7. So counts at a clique can be degree-specific; what they have not done is finish. After
`le_one_of_eight`, no lower-degree example with a clique of size degree − 1 **and at most one contact per
outside vertex** is known to me, so `Excludes 8` in that normal form is not refuted by the test.

**(c) Where 9 does enter.** In blow-ups of C5 the degree bound gives at most ⌊5(Δ + 1)/3⌋ vertices and a
colour covers 2, so Δ colours are needed only if ⌈⌊5(Δ + 1)/3⌋/2⌉ ≥ Δ, that is Δ ≤ 8. For independence
number 2 in general it is the Andrásfai–Erdős–Sós threshold 2n/5 for the complement. Both are counts over the
whole graph. The global consequences of the conjecture are themselves open: fractional chromatic number ≤ 8
(known: Δ − 1/8 in general, 8.869 by Edwards–King at 9, 8.798 conditionally in `proofs/fractional-colouring`)
and independence number ≥ n/8 (known: > n/9).

**(d) What would unlock it: candidates, each a statement that fails the uniformity above.**

1. A count at an 8-clique or 7-clique that uses the order of a larger piece (the analogue of "15 < 17"),
   not only the colours on its boundary.
2. Independence number ≥ n/8, or fractional chromatic number ≤ 8, for a minimum counterexample. Necessary;
   not sufficient; a different toolbox (weights, duality).
3. Regularity of 8-critical graphs with maximum degree 8 (§33). Order 16 is the next case.
4. A bound on the order of a minimum counterexample, which would make the problem a finite search. None known.

Not claimed: that item 1 exists in a form we can state. This section is a diagnosis and a filter, not progress
on the boxes.

## 35. Order 16 settled; orders 17 and 18 reduced to one case; the clique box tested at lower degree (21 December, 19:40 PST)

"Mule": an 8-critical graph with maximum degree ≤ 8 other than K8. Computation on the linked computer
(python-sat); scripts in `research/eight_mules/`.

### (a) Order 16: C5[K3] is still the only mule (argued + computed)

Let G be a mule on 16 vertices. Independence number 2 is impossible (complement triangle-free with minimum
degree ≥ 7 > 2·16/5, so bipartite, so an 8-clique). Three cases:

| Case | Result | How |
| --- | --- | --- |
| G contains C5 ∨ K4 | none | §33(d), computed |
| G contains K7 | none | computed, `mule8_cases.py 16 out` (an independent triple outside the K7; 2,966 colourings) and `16 in` (the triple has one vertex in the K7; 1,930 colourings), a few seconds each. The run of §33 without a fixed triple did not finish and was stopped. |
| neither | impossible | argued. Independence number is then 3 (a 4-set leaves 12 vertices needing 7 colours, hence K7 or C5 ∨ K4 by Gallai). For an independent triple T, G − T has 13 vertices of degree ≤ 7 and a 7-critical subgraph that is not K7, so it is a 7-mule on 13 vertices with independence number ≤ 3: that is C5[K3] minus two non-adjacent vertices (claim `mules7-alpha-le-3`, computed earlier). It has ten vertices of degree 7 and three of degree 6, so it can take at most 16 edges from T, and T needs at least 21. |

Controls: the same script at 15 vertices reproduces "none" (391 colourings); with the no-8-clique clauses
removed it finds graphs at 16 vertices at once (50 found, each with an 8-clique).

### (b) Orders 17 and 18

The case "neither K7 nor C5 ∨ K4" is impossible at both orders (argued, same count; uses `mules7-alpha-le-3`
on 13 to 15 vertices and Brooks' theorem):

- 17: a maximum independent set T has 3 or 4 vertices. With 4: the 13 remaining vertices give T at most
  104 − 2e(F) ≤ 26 edges (F 7-critical on 13 vertices has minimum degree 6), and T needs 28. With 3: F is one
  of the two known 7-mules; capacities 20 (the 14-vertex one) and 16 + 3 against 21 needed.
- 18: T has 3, 4 or 5 vertices; in each case 2e(G − T) ≤ 8(18 − |T|) − 7|T| is below what a 7-mule plus the
  remaining vertices needs (5: 69 < 78; 4: 84, which would force a 6-regular 7-critical graph; 3: 99 < 100).

Computed so far: 17 with C5 ∨ K4: none. Still running when this was written (stopped by timers after 40
minutes): 17 with K7 (both placements), 18 with K7 (both), 18 with C5 ∨ K4.

### (c) The clique box at lower degree (computed)

`normal_form.py K N`: is there a K-critical graph on N vertices with maximum degree ≤ K, no K-clique, and a
(K−1)-clique Q such that **every vertex outside Q has at most one neighbour in Q**? At K = 9 this is the
situation of an 8-clique in a minimum counterexample (`le_one_of_eight`).

| K | Result |
| --- | --- |
| 4 | exists on 8 vertices |
| 5 | none on 7 to 13 vertices; **exists on 14** (31 edges; checked by a separate backtracking colourer: not 4-colourable, every vertex- and edge-deleted subgraph is, no K5, independence number 4) |
| 6 | none on 8 to 14 vertices; 15 and above running |
| 7, 8 | queued; for 8 with a 7-clique in any position, (a) and (b) give none up to 16 |

The K = 5 graph: a 4-clique Q with one contact per vertex; three of the contacts are the independent side of a
K3 ∨ E3, which forces them into one colour c; they also block c on three vertices of a second 4-clique, whose
fourth vertex is then c and is the fourth contact of Q. So c is seen by all of Q. The first version of the
script did not ask for criticality and reported a 13-vertex graph that is not critical; corrected.

Reading. (i) Criticality and the degree bound alone do not exclude a clique in this normal form at K = 5, so
a proof at 9 must use more than those two, or the number 9. (ii) The forcing piece K_{K−2} ∨ E3 is excluded
from a minimum counterexample (identify the three vertices: the smaller graph has no 9-clique, and its
colouring extends), so the K = 5 graph is not an analogue of a minimum counterexample. (iii) The example's
economy does not scale: a vertex forced to a colour costs K − 2 forced neighbours and can block only two
vertices. That is the "one unit of slack" of §27 seen from the other side. Whether a critical example exists
for K = 6, 7, 8 is open here.

Not checked: UNSAT answers have no independent proof check. `mules7-alpha-le-3` is a computed claim of this
project with its own caveats.

## 36. The forcing-gadget ladder, with and without the edge-addition condition (21 December, 20:00 PST)

Computation on the cloud machine this time (the linked computer's tools were not reachable; the searches of
§35 left running there could not be read). Script `research/eight_mules/ladder.py`; python-sat.

**Set-up.** K colours' worth of degree: a (K−1)-clique Q, K − 1 colours, maximum degree K, every outside
vertex with at most one neighbour in Q, t vertices of Q with two contacts and the rest with one. The graph is
vertex-critical. A colouring of G − Q fails to extend exactly when (A) one colour is seen by every vertex of Q,
or (B) K − 2 vertices of Q see the same two colours. The "gadget" is G − Q; its size is n − (K − 1).
The script fixes the contacts and searches the edges among the outside vertices. It agrees with
`normal_form.py` of §35(c) at K = 5 (none on 8 to 13 vertices, graphs on 14).

**The edge-addition condition.** A minimum counterexample satisfies more than criticality: for every set M of
new edges between non-adjacent contacts, one per contact, G − Q + M is still colourable (it is smaller, and a
K-clique cannot appear; §12(b)). `CLOSURE=1` imposes this for every matching M of non-adjacent contacts, except
matchings that create a K-clique. Any pair of contacts forced to share a colour in every colouring violates
it. Rejected graphs give a monotone clause (no graph containing the critical core of G − Q + M, minus M, is
admissible), so the search stays exhaustive.

| K | Without the condition | With the condition |
| --- | --- | --- |
| 4 | gadget on 5 vertices (n = 8) | gadgets on 5 to 8 vertices (n = 8, 9, 10, 11) |
| 5 | none for n ≤ 13; gadgets at n = 14 for t = 0, 1, 2, 3; none for t = 4 | **none for n ≤ 14, every t**; n = 15: none for t = 0, 1; t = 2 not finished in 100 s, t = 3 and 4 not finished in 240 s |
| 6 | none for n ≤ 15 (§35(c)) | none for n ≤ 15 (follows) |

So every 14-vertex example at K = 5 works by forcing a fixed pair of contacts into one colour, which a
minimum counterexample cannot do. With the condition, no example is known at any K ≥ 5.

**Reading (argued).** The step in the 8-clique box that depends on the degree may already be done:
`le_one_of_eight` fails at degree 7, and it is in Lean at 9. What is left of the box is the statement

> T(K): no vertex-critical graph of maximum degree ≤ K has a (K−1)-clique in which every outside vertex has at
> most one neighbour, if it also satisfies the edge-addition condition.

T(9), with the condition as a minimum counterexample has it, is `Excludes 8`. T(4) is false. No counterexample
to T(5) on up to 14 vertices. T(5) is a four-colour problem about a 4-clique with at most eight contacts, small
enough to search and to argue by hand; a proof of T(5) that does not use the number 5 would be a proof of
`Excludes 8`. The filter of §34 does not refute T(K) for K ≥ 5: the known graphs at degrees 5 to 8 with a
clique of size degree − 1 all have an outside vertex with two or more neighbours in it.

Caveats. The condition used here (matchings of contacts only) is weaker than what a minimum counterexample
satisfies, so "none" here is stronger than needed and "found" would not be conclusive. Small orders only.
No independent proof check of UNSAT.

## 37. The ladder, second pass: every clique in normal form; a caveat on the toy case (21 December, 20:50 PST)

Cloud machine again; `research/eight_mules/ladder.py` is now the version used here (`GLOBAL=1`, balanced
colourings first, the two contacts of a clique vertex ordered; sha256 0e72dd41…).

**(a) Only t = K − 2 and t = K − 1 matter under edge addition (argued).** If two vertices a, b of Q each have
a single contact a′, b′, join a′ to b′ (or they are adjacent already). In a colouring of G − Q + a′b′, a and b
each see one colour and the two colours differ, so no colour is seen by all of Q, and a, b are not among K − 2
vertices seeing the same two colours (only K − 3 others exist). The colouring extends. This is `low_unique`,
and the argument does not use the number 9.

**(b) Every (K−1)-clique in normal form.** In a minimum counterexample `le_one_of_eight` holds for every
8-clique, not only for Q. With that imposed on all (K−1)-cliques (`GLOBAL=1`), the edge-addition condition was
never needed: the solver found no critical candidate at all.

| K | n (vertices) | t | Result |
| --- | --- | --- | --- |
| 5 | 13, 14 | 3, 4 | none (seconds) |
| 5 | 15 | 3 | none (216 s) |
| 5 | 15 | 4 | none (373 s) |
| 6 | 14 | 4 | none |
| 6 | 15 | 4, 5 | none (3 s, 2 s) |
| 6 | 16 | 4 | not finished in 60 s |
| 7 | 17 | 5 | none (26 s) |
| 7 | 18 | 5, 6 | not finished in 60 s |
| 8 | 20, 21 | 6 | not finished in 80 s |
| 9 | 23 | 7 | not finished in 100 s |
| 9 | 24 | 7, 8 | not finished in 100 s |

So every 14-vertex example of §35(c) and §36 at K = 5 contains a second 4-clique with an outside vertex that
sees two or three of its vertices (in the one inspected: the triangle of K3 ∨ E3 together with one of the three
forced vertices). The statement tested is now

> S(K): a vertex-critical graph of maximum degree ≤ K in which every (K−1)-clique has only single contacts
> has no (K−1)-clique.

S(9) implies `Excludes 8` (criticality and `le_one_of_eight` are in Lean). No counterexample to S(5) on up to
15 vertices, to S(6) on up to 15, or to S(7) on 17 (its smallest possible order with t = 5), for t ≥ K − 2.

**(c) Caveat on the toy case (argued).** §36 said a proof of T(5) not using the number 5 would prove
`Excludes 8`. That stands, but T(5) and S(5) may well be false for larger graphs for a reason with no analogue
at 9: at degree 5 there are small critical graphs of maximum degree 5 (the C5 blow-ups, 9 and 10 vertices),
and such a graph minus one or two edges forces colour relations among its vertices; glued in away from the
contacts it is not touched by edge addition at the contacts. At 9 the corresponding pieces would be smaller
counterexamples, which minimality excludes. So "none up to 15 vertices" is evidence about small gadgets only,
and a gadget found later at K = 5 would have to be checked for such a piece before it counts against S(9).
The faithful statement adds "no proper part of the graph, after admissible edge additions, needs K colours"
(§12(b)); that is not a finite local condition and was not imposed.

**(d) Cost.** The search time is governed by the number of outside vertices (10: seconds; 11: minutes; 13 or
more: not finished in the time given). Level 9 needs at least 15 outside vertices. An exhaustive ladder at
levels 8 and 9 needs a different method (generation up to isomorphism, or structure fixed by lemmas).

## 38. A lemma at an 8-clique: remove one contact per clique vertex and seven colours are still needed (22 December, 02:10 PST)

G a minimum counterexample, Q an 8-clique, R = G − Q. Known (Lean): an outside vertex has at most one
neighbour in Q, so the *contacts* (outside neighbours) of different vertices of Q are different; a vertex of Q
has one or two contacts; at most one vertex of Q has one contact (`low_unique`).

### (a) A set T always exists (argued)

Take q* ∈ Q and an 8-colouring ψ of G − q*. The seven other vertices of Q have seven colours; let m be the
eighth. Then q* has a contact of colour m (else colour q* with m). For q ≠ q*, move the colour of q to q* and
uncolour q; if that is proper, q must have a contact of colour m. It is proper unless the colour of q is the
colour of the second contact of q*. So **the m-coloured contacts form an independent set T containing a
contact of every vertex of Q, except possibly one vertex** (and of every vertex if q* has a single contact, or
if the second contact of q* has colour m).

*Correction of the search model.* `level9.py` assumed a contact of colour m at all eight vertices also when
every vertex of Q has two contacts (t = 8). That misses the exceptional case above, so its "none" at t = 8 covers
only colourings without the exception. The t = 7 runs remove the single-contact vertex and are not affected.

### (b) Lemma U7 (argued)

**Let T be an independent set of contacts, at most one for each vertex of Q, covering at least seven vertices
of Q. Then G − Q − T is not 6-colourable.**

Proof. Let U = R − T and γ a colouring of U with colours 3,…,8. Split T into two parts of sizes at most 4,
coloured 1 and 2. This colours R properly. A vertex of Q then has at least 6 free colours, so by Hall's theorem
the colouring extends to Q unless (A) one colour is seen by all eight vertices of Q, or (B) seven of them see
the same two colours. (B) is impossible: the seven would include at least six vertices with a contact in T,
all of the same colour 1 or 2, and each colour is on at most four. In (A) the colour is not 1 or 2 (a vertex
without contact in T, or the other half of T). So it is some b ≥ 3, and every second contact y of the vertices
covered by T has γ(y) = b. If some such y can be given another of the colours 3,…,8, do it; (A) is gone.
Otherwise every such y has neighbours in U of all five other colours, so at most three neighbours in T (a
contact has at most 8 neighbours in R). Pick one, y₀; choose the part of colour 1 inside T − N(y₀), three or
four vertices; recolour y₀ with 1. Now b is not seen by the vertex of Q above y₀, colour 1 is seen by at most
five vertices, colour 2 by at most four, and (B) is impossible as before. The colouring extends: G is
8-colourable. ∎

So **G − Q − T contains a 7-critical subgraph**: a 7-clique, or a graph on at least 9 vertices with at least
31 edges (Gallai: no 7-critical graph on 8 vertices; on 9 it is C5 ∨ K4). Compare `disjoint_six_of_minimum_order`
(a 6-clique disjoint from Q, 39,567 lines of Lean): this is a statement about colours, not cliques, one step
higher, with a ten-line proof. It is not rung 7 of §25 (a 7-clique outside Q), but it is its chromatic form,
and it survives the removal of T.

### (c) Order (argued; computed in part)

Use the normal form (`exists_nearly_regular`: all degrees 9 except at most seven pairwise adjacent vertices of
degree 8; adding edges keeps Q). T is independent, so at most one vertex of T has degree 8; every vertex of T
has all its neighbours outside Q in U. With |T| = 8 that is at least 63 edges from T to U, and

    2 e(U) ≤ 8 · (contacts in U) + 9 · (other vertices of U) − 63,

which must be at least 42 for a 7-critical subgraph. If one vertex of Q has a single contact (take it as q*,
so |T| = 8): 7 contacts in U, hence at least 6 other vertices, n ≥ 29. If all have two contacts and |T| = 8:
8 contacts in U, at least 5 others, n ≥ 29. If all have two contacts and only |T| = 7 is available: 9 contacts
in U, at least 55 edges from T, at least 3 others, n ≥ 27.

**A minimum counterexample that contains an 8-clique has at least 27 vertices, and at least 29 unless every
8-colouring of every G − q (q ∈ Q) is of the exceptional kind in (a).**

Computed (`research/eight_mules/level9.py`, cloud machine, python-sat; the lemma is not used, only (a), the
normal form, criticality and le_one): t = 7: none on 23, 24, 25 vertices (seconds); t = 8 without the exception:
none on 24, 25. The 26-vertex runs did not finish in 4 to 6 minutes; with an explicit "at least 21 edges in U"
clause the solver did no better (counting arguments are hard for it), so 26 to 28 rest on the count above.
No positive control exists for this search (nothing satisfies its constraints as far as it got).

### (d) What it does not give

No contradiction: ψ itself 7-colours R minus the whole colour class of m, and that class may be larger than T
or U may need exactly 7. The lemma says what the outside of an 8-clique must look like (a 7-chromatic piece
that avoids a full set of contacts), not that it cannot exist. Not in Lean.

## 39. In Lean: the outside of an 8-clique is not 6-colourable (22 December, 08:50 PST)

`proofs/k7-minimum-additions/Outside.lean` (321 lines; Konigsberg `2c488cf`, run 51108592958, 6 theorems
audited, axioms `propext`, `Classical.choice`, `Quot.sound`; both builds passed at the first attempt).

| Theorem | Statement |
| --- | --- |
| `not_six_of_two_contacts` | No minimality. G not 8-colourable; Q eight vertices, each with at most two outside neighbours; no outside vertex with two neighbours in Q; x₀, x₁ non-adjacent outside neighbours of two different vertices of Q. Then G − Q − {x₀, x₁} has no proper 6-colouring. |
| `exists_far_contacts` | Minimum G, Q an 8-clique: such x₀, x₁ exist. |
| `outside_minus_two_not_six` | Minimum G, Q an 8-clique: for some non-adjacent x₀, x₁ outside Q, G − Q − {x₀, x₁} is not 6-colourable. |
| `outside_not_six` | Minimum G, Q an 8-clique: G − Q is not 6-colourable. |

**The proof found while formalising is simpler than §38(b)** and needs only two contacts. Give x₀ and x₁
colour 0, the other outside neighbour of q₀ colour 7, everything else its colour among 1,…,6. Then q₀ sees only
0 and 7, q₁ sees 0 and not 7, and no other vertex of Q sees 0. No colour is seen by all eight, and seven
vertices with the same two colours would include one of q₀, q₁ and one other vertex, which differ on colour 0.
`k8_alternative` extends the colouring. Existence: if all contacts of different vertices of Q were adjacent,
one contact of each vertex would form a second 8-clique, and a second contact (`low_unique` gives one) would
have seven neighbours in it, against `le_one_of_eight`.

Relation to §38: §38(b) removes a whole independent set T of contacts and is argued only; the count in §38(c)
uses that form. What is in Lean is the two-contact form. Relation to the ladder of §25: `disjoint_six` gives a
6-clique outside Q; this gives chromatic number at least 7 outside Q, hence a 7-critical subgraph there. It is
the chromatic form of rung 7. It is not rung 7 (a 7-clique outside Q), and it does not touch the two boxes.

What a 7-colouring of the outside must look like (argued, same colouring with seven colours 1,…,7 outside):
it fails to extend only if one colour is on the second contacts of both q₀ and q₁ and on a contact of every
other vertex of Q. So if G − Q − {x₀, x₁} is 7-colourable, each of its 7-colourings has such a class, for every
admissible choice of q₀, x₀, q₁, x₁.

**Note on §35 (read 22 December, 09:00 PST, from the linked computer).** The searches left running there on
21 December all ended at their time limits without a decision: order 17 with a K7 (both placements, 30
minutes each), order 18 with a K7 (both) and with C5 ∨ K4. `normal_form.py`: K = 6 none up to 15 vertices,
16 undecided; K = 7 none on 9 to 15, 16 undecided. So the classification of §35 stands at order 16.

## 40. One round on Case B (largest clique 7) (22 December, 09:40 PST)

Setting: G a minimum counterexample with no 8-clique, Q a 7-clique. A vertex of Q has 2 or 3 outside
neighbours; an outside vertex has at most 6 neighbours in Q.

**(a) When a colouring of G − Q fails to extend** (`k7_alternative`, Lean): two colours are each seen by all
seven vertices of Q, or six vertices of Q see the same three colours. Seven vertices, eight colours: failure
is harder to force than at an 8-clique.

**(b) The marking argument carries over (Lean).** `not_six_of_shared_contact` in `Outside.lean` (Konigsberg
`a511a2f`, run 51118412724, 7 theorems audited in the file, standard axioms; first build). If x is outside Q
with at least two neighbours and at least two non-neighbours in Q, then G − Q − x is not 6-colourable. Proof:
x gets colour 0, another outside neighbour y₀ of a neighbour q₀ of x gets colour 7, the rest 1,…,6. Colour 0
is seen exactly by the neighbours of x, so six vertices cannot see the same colours; q₀ sees 0, 7 and at most
one more colour, so two colours seen by all seven would include 7, and y₀ is not adjacent to all of Q.
Stated without minimality; for a 7-clique of G the hypotheses hold (argued: degree ≤ 9, no 8-clique).

**(c) With seven colours outside (argued).** Colour x with 0 and G − Q − x with 1,…,7. Extension fails only if
two colours a, b are each seen by all seven vertices; then every neighbour of x in Q has exactly two further
outside neighbours, coloured a and b. So if x has a neighbour of degree 8 in Q, G − Q − x is not 7-colourable.
If every outside vertex has at most one neighbour in Q, the two-contact argument of §39 applies unchanged.

**(d) The test of §34 on these statements.** All of (a) to (c) hold in C5[K3] at degree 8 with Q a 6-clique
and one colour fewer (there G − Q − x contains a 6-clique). In C5[K3] the failure pattern is forced like this:
the two outside triples are both joined to a third triple, which uses 3 of the 7 colours, so the two triples
share at least 3 + 3 − 4 = 2 colours. The same shape at degree 9 has a 7-clique split 4 + 3, outside cliques
of sizes a₅, a₃ ≤ 3 and a middle clique of size a₄ with a₅ + a₄ ≤ 6 and a₃ + a₄ ≤ 7, hence a shared count of
at most a₃ + a₄ + a₅ − 8 ≤ 1 < 2. So in this family the number 9 enters as a count of the colours consumed by
the neighbours of the contacts, one step away from the clique, not at the clique.

**Verdict.** Case B is not easier. One more Lean lemma, parallel to Case A; no step that separates 9 from 8.
The obstacle is the same in both cases: the rest of the graph must force a colour pattern on the contacts in
every colouring, and the proof has to count what that forcing costs.

## 41. An attempt to finish Case A: what it gave (22 December, about 10:25 PST; first stamped 11:10 by estimate, corrected against the clock)

Asked to finish the proof from the refereed skeleton. **It is not finished.** Goal A and Goal B are open as
before. This section records what the attempt produced and where it stopped. Notation: G a minimum
counterexample, Q an 8-clique, R = G − Q; the *contacts* are the outside neighbours of Q (16 distinct vertices
when all of Q has degree 9, by `le_one_of_eight`), in 8 *groups* of two; s(c) is the number of vertices of Q
that see colour c.

### (a) Lean

- `not_seven_of_full_mark`, `outside_minus_mark_not_seven` (`Outside.lean`; Konigsberg `958a1ef`, run
  51132171483, 9 theorems audited). Z independent outside Q, containing every contact of some q₀, a contact of
  some q₁ ≠ q₀, and no contact of some p: then R − Z is not 7-colourable. Proof: colour Z with one new colour;
  q₀ then sees only that colour, so neither failure pattern can occur. This is the 7-colour statement of
  section 38 ("argued") in machine-checked form, and it is one colour stronger than section 39. Caveat: R may
  contain other 8-cliques, and then the statement is true for a trivial reason; it has content when Z meets
  every 8-clique of R.
- `goodEight_of_spread`, `goodSeven_of_spread`, `goalA_of_spread`, `goalB_of_spread` (`Skeleton.lean`;
  Konigsberg `26d0ea5`, run 51134297482, 9 theorems audited). If every colour is seen by at most 6 vertices of
  an 8-clique (5 of a 7-clique), the colouring is good. Both failure patterns need a colour with s ≥ 7
  (s ≥ 6). Budget: the sum of s(c) over colours is at most 16, so at most two colours can have s ≥ 7.

### (b) Matchings are free (argued)

Adding to G a set M of pairwise disjoint new edges creates no 9-clique. A 9-clique using k ≥ 1 edges of M
means G contains K9 minus k disjoint edges on a set W. k = 1: W contains an 8-clique and a further vertex
adjacent to 7 of it, against `le_one_of_eight`. k ≥ 2: colour G − W by minimality; the two ends of each
missing edge have at most 2 neighbours outside W each, so their lists (≥ 6 of 8 colours) share at least 4
colours, and the k pairs can take k different shared colours; the remaining 9 − 2k vertices form a clique
with lists of size ≥ 7 − k ≥ 9 − 2k for k ≥ 2, so they can be coloured. Contradiction.

### (c) The pattern lemma (argued; the combinatorial step computed)

Assume all of Q has degree 9. Let T = {x₁,…,x₈} be one contact per group and T′ = {y₁,…,y₈} the others. For a
cyclic permutation σ of the groups let M = {yᵢ x_σ(i)}. R + M has maximum degree ≤ 9 (each contact has degree
≤ 8 in R and lies in one edge of M) and no 9-clique by (b), and fewer vertices than G, so it has an
8-colouring φ. As a colouring of R it has a failure pattern. The groups and M together form one 16-cycle.
A colour class hitting all 8 groups and containing no edge of M has exactly one vertex on each group and on
each edge of M, so it is T or T′. A pair of classes giving seven groups the same two colours 2-colours a
14-vertex path of that cycle, so it is T and T′ minus one group. Hence: **φ has T as a whole colour class on
the contacts, or T′, or seven of T in one colour and the matching seven of T′ in another.** Consequences:
(1) for every such T: T is independent, or T′ is, or both become independent after deleting one group;
(2) the set of contact patterns realised by colourings of R is large: one pattern of this kind for each of
the 128 pairs {T, T′}. Check of the combinatorial step by enumeration (linked computer): for 200 random
8-cycles σ, the classes of the first kind are exactly T and T′ and the colourings of the second kind exactly
the two alternating ones for each omitted group; a control with two 4-cycles gives 4 and 32, as it should.

Consequence (1) restricts edges among contacts: two disjoint edges inside T together with two disjoint edges
inside T′ are impossible unless one group meets all four. So the contacts are close to independent, which is
the case in which adding edges gives nothing further (see (e)).

### (d) Locking and linking (argued)

Let φ be an 8-colouring of R in which the seven vertices of S = Q − q* see exactly {a, b} and q* does not
see b. Let x be an a-coloured contact of q ∈ S.
- If some colour c ≠ a is absent from the neighbours of x in R, recolour x with c. Then q does not see a, so
  no colour is seen by all of Q except possibly b, which q* does not see; and seven vertices seeing the same
  pair would have to be S − q together with q*, which does not see b. The colouring is good: contradiction.
  So x has all seven other colours on its (at most 8) neighbours in R.
- For c ∉ {a, b} exchange a and c on the component K of x in the subgraph induced by these colours. If k of
  the seven a-coloured contacts of S lie in K, the result is bad only if k = 7. So all seven lie in K.
The same holds with a and b exchanged when q* does not see a. For the pattern "all of Q sees exactly {a, b}"
recolouring one a-contact and one b-contact of different groups gives a good colouring, so, apart from an
adjacency exception, seven of the a-contacts are locked or seven of the b-contacts are. For the pattern "one
colour a seen by all, not the other pattern" every a-contact whose partner is not a is locked.

So in every case some colour sits on locked contacts of at least seven vertices of Q, and in the main cases
these are joined pairwise by two-colour components for six other colours. This is the situation at the start
of the classical proof of Brooks' theorem. The classical continuation needs the two-colour components to be
paths, which holds when the number of colours equals the degree. Here the degree is one more than the number
of colours, an inner vertex of a component can have three neighbours in the other colour and still see all
seven other colours (3 + 6 = 9), and the argument has no next step. **This is where the attempt stopped.**

### (e) One reduction is not enough (argued)

Suppose G is 9-regular and the 16 contacts are pairwise non-adjacent. Replace Q by any gadget: at most 7 new
vertices and added edges. Only contacts have a spare degree, one each, so each contact receives at most one
new edge. Then some bad pattern on the contacts extends to the gadget, so the reduced graph has a colouring
that is bad for Q. Reason: the added edges among contacts form a matching M, and some T with one contact per
group contains no edge of M. Give T colour 1 and the other eight contacts colours 2 and 3, four each, with
the edges of M inside them two-coloured. Every gadget vertex keeps colours 4,…,8. A gadget H on at most 7
vertices that is 5-colourable accepts. Otherwise H contains a 6-clique. If H is a 7-clique, a failure needs
two colours seen by all seven vertices, or three colours seen by six; colours 2 and 3 sit on 4 contacts each
and reach at most 4 gadget vertices. If H is a 6-clique plus a vertex w, give w and a non-neighbour of it
colour 4; the other five need a common list of four colours to fail, that is all five seeing 1, 2 and 3,
which again colour 2 cannot do. So the gadget accepts a bad pattern, and line 3c applied once cannot prove
Goal A in this case. Arithmetic behind it: to exclude by added edges alone a colour on all 8 groups, every
independent set of contacts must have at most 7 vertices, which needs at least 11 edges among the contacts,
22 spare degrees; removing Q frees 16. Sixteen is exactly enough for 8 edges, which leaves the patterns of (c).

### (f) Where this leaves the proof

Open: Goal A, Goal B. New in Lean: the 7-colour marking lemma and the spread criterion. New on paper: (b)–(e).
What a proof of Goal A now has to do, in the case (c) and (e) leave: take one of the 128 colourings of (c),
with eight (or seven) locked contacts of one colour joined by two-colour components, and reach a colouring
with s(c) ≤ 6 for all c by exchanges. The obstacle is the one named in (d), and it is the standard obstacle
for this conjecture, not one special to our set-up. Not checked: (b)–(e) against Chris's library of
statements, which may contain some of them.

## 42. Second attempt: the Brooks position exactly, a move that replaces two-colour paths, and a known base case (22 December, 10:45 PST, clock checked)

**Not finished.** Goal A and Goal B are open. Notation as in section 41.

### (a) The colourings of the pattern lemma are in the position of Brooks' proof (argued)

Take a colouring φ from 41(c) of the first shape: T = {x₁,…,x₈} is the whole class of colour a on the contacts,
and suppose no seven of the other contacts y₁,…,y₈ share a colour. Such a φ is proper for R + M_σ′ for *every*
cyclic σ′, because every edge of M_σ′ joins T to its complement.
- Each xᵢ has all seven other colours on its neighbours in R. (Else recolour xᵢ inside a graph R + M_σ′ in
  which its new neighbour does not have the free colour; the result is proper there, T is no longer a class,
  so by 41(c) seven of the y's share a colour.)
- For every colour c ≠ a, all eight xᵢ lie in one component of the subgraph of R + M_σ′ induced by a and c, for
  every σ′; hence in one component in R itself, apart from one explicit exception (xⱼ alone with yⱼ, when yⱼ
  has colour c).
- If c and d each occur once on the neighbours of xᵢ, at u and w, then u and w lie in one component of the
  subgraph induced by c and d. (Else exchange c and d on the component of u; colour c is then free at xᵢ.)
An xᵢ has at most 8 neighbours in R and 7 colours to show, so at least six colours occur once. So the
neighbours of each xᵢ are pairwise joined by two-colour components, as in Brooks' proof.

**The count that separates the two situations.** Call *excess* the number of neighbours of a vertex minus the
number of colours other than its own that they must show to lock it. In Brooks' theorem (Δ colours) the
special vertex has excess 0 and every other vertex excess 1, and excess 1 forces inner vertices of two-colour
components to have degree 2 there. Here (Δ − 1 colours) a contact has excess 1 and every other vertex excess
2; an inner vertex can have three neighbours of the other colour. Every statement above is what Brooks' proof
derives; the step from "joined" to "joined by a path" is what excess 2 removes.

### (b) Edges between contacts (argued; the deduction computed)

By 41(c), for every T: T is independent, or its complement T′ is, or for one group g every edge inside T
passes through the contact of g in T and every edge inside T′ through the contact of g in T′. Consequence:
**any two disjoint edges of G between contacts of different groups contain the two contacts of one group**,
and there are at most 3 pairwise disjoint such edges. Checked by enumeration on the linked computer: of the
4,760 pairs of disjoint cross edges, the condition holds exactly for those that split a group (0
disagreements); the largest compatible matching has 3 edges; a star from one contact to seven others is
compatible, so this does not bound the number of edges.

### (c) A move that does not need paths: rotation (argued; the technique is Rabern's)

Let φ be a proper colouring, A the class of colour a, A₀ ⊆ A, and for each z ∈ A₀ a neighbour v_z such that
(1) the colour of v_z occurs on no other neighbour of z, (2) the v_z are distinct and pairwise non-adjacent,
(3) every a-coloured neighbour of every v_z lies in A₀. Give each v_z colour a and each z the old colour of
v_z. The result is proper: two v's are non-adjacent; a v_z has no a-coloured neighbour left, by (3); z has no
neighbour of its new colour, by (1), and two members of A are never adjacent. A member of A₀ with a free
colour may simply take it. A two-colour exchange is the special case where all the v_z have one colour.
Rotation lets every z choose its own colour, so it can avoid a vertex that every two-colour component is
forced through. It is the recolouring technique of L. Rabern, *Coloring graphs with dense neighborhoods*
(arXiv 1209.3646, section 3), where the sets of uniquely coloured neighbours are the parts of an independent
transversal problem. Existence of a rotation is guaranteed there by Haxell-type lemmas (parts of size at
least twice the maximum degree between parts), which need dense neighbourhoods. In our case each locked
contact offers at least six choices and each locked vertex of degree 9 at least five, against degrees up to
8 between parts, so those lemmas do not apply directly. **Open sub-question:** in a colouring as in (a), is
there a rotation with x₁ ∈ A₀ that changes the colour of no other contact? If yes, Goal A follows in that
case (the group of x₁ no longer sees a, so no colour is seen by all of Q, and no seven vertices see the same
pair). Two-colour components cannot do this by (a); rotations are not excluded by (a).

### (d) A base case that is already a theorem (quoted, and derived)

Rabern, same paper, Theorem 4.3 (as reported by a reading of the arXiv text, not checked line by line): a
graph with χ ≥ Δ ≥ 9 in which every vertex lies in a clique on 2Δ/3 + 2 vertices contains K_Δ. At Δ = 9 the
clique size is 8. In a minimum counterexample this also follows from Haxell's bound: 8-cliques are pairwise
disjoint (`eight_cliques_disjoint`) and every vertex of one has at most 2 neighbours outside it, so if every
vertex lay in an 8-clique the edges between cliques would form a graph of maximum degree 2, whose strong
chromatic number is at most 3·2 − 1 = 5 ≤ 8 (Haxell 2004; strong k-colourability is monotone in k, Fellows),
giving an 8-colouring. **So the set W of vertices in no 8-clique is non-empty.** The margin is real: 5
against 8.

This suggests a ladder on W with a proved bottom rung, which the earlier ladders did not have:
W = ∅ (theorem) → W one vertex → W independent → G[W] of maximum degree 1 → … → Goal A in general.
It also suggests a different choice of smallest counterexample: fewest vertices outside 8-cliques first,
then fewest vertices. Under that choice a graph with fewer vertices outside 8-cliques is 8-colourable even
if it is larger. Costs: G − q for q in an 8-clique is no longer "smaller", so the side lemmas proved by
deleting a clique vertex (`le_one_of_eight` among them) must be re-proved or dropped; the proof line of Case
A itself (delete all of Q) survives.

### (e) Why 8-cliques cannot be the source of a failure (argued in outline; not a proof)

An 8-clique fails when the colours on its contacts are concentrated (one colour at all eight vertices, or
two at seven). An ordinary vertex fails when its neighbours are spread (all eight colours present). A gadget
made of 8-cliques rejects only concentrated patterns and, by the margin in (d), plausibly only when one of
its cliques alone fails; so replacing Q by any structure of 8-cliques cannot force a good colouring (it
would need, for each of the 256 choices of T, a clique attached to exactly T, and each contact has one spare
degree). In a counterexample the concentration must therefore be produced by W. This is the content of the
conjecture for graphs without 8-clique, which is why Case A has not been easier than Case B.

### (f) Status

Open: Goal A, Goal B. New: (a)–(c) argued; (b) with a computed check; (d) a quoted theorem and a short
derivation; (e) outline only. Not in Lean. Next step proposed: the first rung above the bottom, "W is not a
single vertex", by Rabern's technique, where the only vertex without a clique has nine neighbours in nine
different 8-cliques.

## 43. The first rungs of the W-ladder: independent transversals do the work (22 December, 11:00 PST)

Setting: G a minimum-order counterexample with an 8-clique. 𝒬 is the set of all 8-cliques; they are pairwise
disjoint (`eight_cliques_disjoint`) and each of their vertices has at most 2 neighbours outside its clique
(`out_card_le`). W is the set of vertices in no 8-clique. The edges between different cliques form a graph H
of maximum degree at most 2. For S ⊆ W and Q ∈ 𝒬 the *shadow* of S on Q is the number of vertices of Q with
a neighbour in S; a single vertex has shadow at most 1 (`le_one_of_eight`).

Two quoted theorems of P. Haxell. **(IT)** If a graph has maximum degree Δ and its vertices are partitioned
into parts of size at least 2Δ, there is an independent set with one vertex in each part, and one containing
any prescribed vertex. **(SC)** A graph of maximum degree Δ is strongly k-colourable for every k ≥ 3Δ − 1:
for every partition into parts of size k there is a proper k-colouring using every colour once in each part
(*On the strong chromatic number*, 2004; monotone in k by Fellows). For Δ = 2: parts of size 4 for (IT),
k ≥ 5 for (SC).

### Theorem T (argued from IT and SC)

*If W is the union of three independent sets W₁, W₂, W₃ whose shadows on every 8-clique are at most 4, 3 and
2, then G is 8-colourable.* So no minimum counterexample has such a W.

Proof. The sets Q ∖ N(W₁) have at least 4 vertices; by (IT) in H choose one vertex of each, forming an
independent set I₁; give W₁ ∪ I₁ colour 1. The sets Q ∖ (N(W₂) ∪ I₁) have at least 8 − 3 − 1 = 4 vertices;
choose I₂; colour 2 on W₂ ∪ I₂. The sets Q ∖ (N(W₃) ∪ I₁ ∪ I₂) have at least 8 − 2 − 2 = 4; choose I₃; colour
3 on W₃ ∪ I₃. Five vertices of every clique remain; by (SC) with Δ = 2, k = 5 they receive colours 4,…,8,
each once per clique, properly on H. Every edge is proper: inside W by independence of the Wⱼ; between W and
a clique because Iⱼ avoids N(Wⱼ); inside a clique because its 8 vertices get 8 different colours; between
cliques by independence of the Iⱼ and by (SC). ∎

**Corollaries.** (1) |W| ≥ 4: three or fewer vertices are three singletons with shadows at most 1. This is
the rung "W is not a single vertex", and two more. (2) If |W| = 4 then W is a 4-clique. (3) More generally W
is not 3-colourable with classes of at most 4, 3 and 2 vertices.

### Theorem S (argued; the repair step is the Aharoni–Berger–Ziv argument with lists)

*If G[W] has an 8-colouring in which, for every 8-clique Q and every colour c, at most 2 vertices of Q have a
neighbour in W of colour c, then G is 8-colourable.* G[W] always has an 8-colouring (minimality), so the
content is the spread condition.

Proof. A vertex v of a clique is forbidden the colours F(v) of its neighbours in W; its degree in H plus
|F(v)| is at most 2. First colour each clique alone, bijectively, avoiding F: possible by Hall's theorem,
because a failure needs a colour forbidden at 7 or 8 vertices of the clique. Now insert the edges of H one
at a time. If the new edge xy has both ends of colour c, keep x. In every other clique let z be its vertex
of colour c and let its admissible set consist of the vertices v with c ∉ F(v) whose colour is neither in
F(z) nor on a neighbour of z in H: at least 8 − 2 − 2 = 4 vertices. By (IT) there is an independent set
containing x and one admissible vertex v of every other clique. In each clique exchange the colours of v
and z. The new class of colour c is that independent set; each z takes a colour absent from F(z) and from
its H-neighbours (two old c-vertices are adjacent only if they are x and y, and x does not move); lists are
respected. The colouring is proper on the enlarged H. ∎

**Corollary.** (4) Some 8-clique has at least 3 vertices with a neighbour in W (otherwise every colouring of
G[W] is spread enough).

### What this is and is not

- Not in Lean; both proofs rest on quoted theorems of Haxell. Sanity test of the conclusion of Theorem T on
  the linked computer: 60 random graphs made of 9–16 disjoint 8-cliques, 1–3 extra mutually adjacent vertices
  of degree 9, and random edges between cliques; all 8-colourable; control K9 not.
- The margins: (IT) needs 4 of 8, (SC) needs 5 of 8. Theorem T spends 4 + 3 + 2 = 9 units of shadow per
  clique, Theorem S 16. A clique can have up to 16 contacts in W, so Theorem S is exactly at the average: it
  needs a colouring of G[W] that puts every colour on the contacts of at most two vertices of each clique.
- **The reduction this gives.** Case A (Goal A) follows from a statement about graphs without 8-clique:
  *every 8-colourable K8-free graph of maximum degree 9, with any system of attachment sets as above, has an
  8-colouring that is spread in the sense of Theorem S.* Whether that statement is true is not known to us.
  It replaces "one clique, threshold 6, colour everything else" (Goal A′) by "all cliques, threshold 2,
  colour only W". The clique part of the graph is then handled entirely by transversal theorems, with no
  two-colour exchanges.
- Next rungs: |W| = 4 (W a 4-clique), W independent. For W independent the colouring of G[W] is free, and
  the question becomes a pure assignment problem: colour W so that all shadows are at most 2 (Theorem S), or
  split it in three with shadows 4, 3, 2 (Theorem T).

## 44. On Landon Rabern's method: one colour class is enough, and a theorem about 7-cliques (22 December, 11:40 PST, clock checked)

**Not finished.** Goal A and Goal B are open. Source for this section: L. Rabern, *Coloring graphs with dense
neighborhoods*, arXiv 1209.3646, sections 2–4, read through a text extraction (statements below marked
"quoted" were not checked line by line against the PDF). Notation of section 43.

### (a) What the paper proves at our parameters (quoted)

ω(v) is the size of a largest clique containing v and ρ(G) the maximum of d(v) − ω(v). *Lemma 4.2:* for
k ≥ 9, a graph with Δ ≤ k, ω < k and ρ ≤ k/3 − 2 is (k − 1)-colourable. At k = 9 this is ρ ≤ 1: every vertex
of degree 9 in an 8-clique and every vertex of degree 8 in a 7-clique. *Theorem 4.3* is the corollary "every
vertex in a clique on 2Δ/3 + 2 vertices". *Lemma 4.1:* if G has no induced d₁-choosable subgraph, Δ ≥ 8, no
K_Δ, and (Δ + 5)/2 ≤ t ≤ Δ − 1, the union of the maximal cliques with at least t vertices is partitioned into
sets Dᵢ, each a clique Cᵢ or Cᵢ plus one vertex with at least t − 1 neighbours in Cᵢ. The proof of Lemma 4.2
takes a critical edge xw, a colouring of G − xw, and repairs the colour class of x by an independent
transversal of the cliques (his Lemma 2.3, a lopsided transversal lemma, with t = Δ/3 − 1).

### (b) Theorem H and Theorem U (argued; one quoted theorem each)

**Theorem H.** *A graph whose vertices can be partitioned into parts of at most 8 vertices so that every
vertex has at most 3 neighbours outside its part is 8-colourable.* Proof: the edges between parts form a
graph of maximum degree 3; by Haxell's theorem it is strongly k-colourable for k ≥ 3·3 − 1 = 8; a strong
8-colouring uses 8 different colours inside each part, so it is proper inside parts whatever edges they
have, and proper between parts. ∎ No minimality is used.

**Theorem U.** *If every vertex of a minimum counterexample lay in a clique on 7 vertices, G would be
8-colourable. So some vertex lies in no 7-clique.* Proof: a minimum counterexample is vertex-critical with
χ = Δ = 9, so it has no induced d₁-choosable subgraph; Lemma 4.1 with t = 7 partitions V into parts that are
cliques of 7 or 8 vertices, or a 7-clique plus one vertex with at least 6 neighbours in it (an 8-clique plus
a vertex with 7 neighbours in it is excluded by `le_one_of_eight`). In every part each vertex has at least 6
neighbours inside, so at most 3 outside. Apply Theorem H. ∎

This goes one step beyond Lemma 4.2 at k = 9, which needs the vertices of degree 9 in 8-cliques. The step
comes from using Haxell's bound 3Δ − 1 where the paper uses the 3Δ argument. The method is not new:
Cranston and Rabern, *A note on coloring vertex-transitive graphs* (arXiv 1404.6550, section 5), apply
Haxell's bound in the same way at Δ = 13 with 4 neighbours outside each part (12 ≥ 3·4 − 1). Whether the
statement at Δ = 9 with 7-cliques is written down anywhere I have not checked. It is not a corollary for
vertex-transitive graphs here, because we have a 7-clique only in a minimum counterexample.

**It passes the test of section 34 and shows where 9 enters.** One degree down the statement is "every vertex
in a 6-clique, hence 7-colourable", and C5[K3] refutes it. The arithmetic: a vertex in a clique two short of
the degree has 3 neighbours outside, and 3·3 − 1 = 8 is the number of colours at degree 9 and one more than
the number at degree 8. It is the first statement about 7-cliques in this record with that property, and it
concerns both cases: in Case B it says that the 7-cliques do not cover the graph.

### (c) Theorem R: one colour class is enough (argued; the construction tested)

*Let x lie in an 8-clique Q₀, let w be a neighbour of x outside Q₀, and let π be an 8-colouring of G − xw
(necessarily π(x) = π(w)). Let S be the set of vertices of W with the colour of x. If every 8-clique has at
most 2 vertices with a neighbour in S (for Q₀: among its vertices other than x), then G is 8-colourable.*

Proof, case w ∈ W. Let 1 be the colour of x and zᵢ the vertex of colour 1 in the clique Qᵢ. Let Aᵢ consist of
the vertices v of Qᵢ with no neighbour in S whose colour is not on a neighbour of zᵢ outside Qᵢ (zᵢ itself
included), and remove x from A₀. Each Aᵢ has at least 8 − 2 − 2 = 4 vertices (A₀: 7 − 1 − 2). By Haxell's
transversal theorem choose vᵢ ∈ Aᵢ pairwise non-adjacent. Give vᵢ colour 1 and zᵢ the old colour of vᵢ. The
new class of colour 1 is S together with the vᵢ, which is independent; each zᵢ receives a colour absent from
its neighbours; x no longer has colour 1 and w keeps it. Case w in another 8-clique: keep x and take a
transversal through x, as in the paper. ∎

Members of S that have a free colour can be recoloured first, so only the *locked* vertices of S count.
Compared with Theorem S: there every colour had to be spread on W; here a single colour class has to be
light on W, because the starting colouring is already proper except on one edge.

Test (linked computer): 400 random graphs made of 9–12 disjoint 8-cliques and 2–12 further vertices, with a
colouring of G − xw from a solver. The hypothesis held in 332; in all 332 a transversal was found and the
recoloured graph was properly coloured; in the other 68 a transversal also existed and the result was
proper. This tests the recolouring rules, not the quoted transversal theorem.

**Corollaries** (G a minimum counterexample with an 8-clique).
- (R1) Let w ∈ W. In every 8-colouring of G − w, every colour that occurs exactly once on the neighbours of
  w, at a vertex of an 8-clique, is used on at least two further vertices of W (indeed two that, with w or a
  third, have neighbours at three vertices of one 8-clique). If all neighbours of w lie in 8-cliques, at
  least 7 colours are of this kind, so |W| ≥ 15.
- (R2) Let x be in an 8-clique. In every 8-colouring of G − x, the colour missing on the rest of its clique
  is carried by at least three vertices of W with neighbours at three different vertices of one 8-clique.

### (d) What a proof of Case A now needs

A vertex x of an 8-clique and an 8-colouring of G − x in which the colour missing at x's clique is light on
W in the sense of (c). Every 8-clique is then repaired by transversals; no two-colour exchange is used. What
resists is the rigidity of the vertices of W: a locked vertex of W has 9 neighbours showing 7 colours and no
transversal theorem moves it. Rotations (section 42(c)) can move up to three such vertices into cliques in
one step (the lopsided lemma lets a transversal avoid up to 3 prescribed vertices); beyond that I have no
argument.

### (e) Ladders, restated

- 8-cliques: W = ∅ (theorem) → |W| ≤ 3 (Theorem T) → W independent with all neighbours in cliques (then
  |W| ≥ 15 by R1; open) → general.
- 7-cliques: every vertex in a 7-clique (Theorem U) → one vertex outside (open; the margin in Theorem H is
  zero, so the transversal repair of (c) is not available for parts of 7) → general (Goal B).

## 45. First-pass check of a candidate proof from Chris (22 December, about 12:00 PST; first stamped 12:10 by estimate, corrected against the commit time)

Document: "The Borodin–Kostochka conjecture at maximum degree nine. Candidate proof for scrutiny · A353 v2 ·
22 December 2026", 61 pages, prose, received as a PDF; Chris published it at `proofs/bk9-candidates/A353-v2.pdf` (commit `de240fb`) while this check was being written. Strategy:
split V into two sides without 5-clique and show each is 4-colourable; minimise a cost on partial
partitions; a recurrence argument on exchanges forces a 5-critical "witness" of maximum degree 5 on one
side; Kostochka–Yancey then gives two cases, non-Ore (excluded by a "static theorem", chapters IX–XI) and
Ore (reduced to graphs built from K5 by "low splits" of order at most 17, excluded in XV).

**Status under the rule of evidence: not proved.** It is not in Lean. I did not find an error that breaks it,
and I did not verify it. What was done:

Checked and found correct.
- I–II against Lean: "one contact at an eight" is `le_one_of_eight`; "at most three at an eight" is
  `le_three_of_eight`. Re-derived by hand: K6 with three independent completions; a 7-clique with two
  non-adjacent completions; "a vertex missing two members of a clique sees at most three of it".
- I §1, the coefficient claim: computed the coefficient of the stated monomial in the graph polynomial for
  clique orders 4–7; it is ±1 for non-adjacent tips and ±2 for adjacent tips, non-zero as claimed; at order
  4 the list sizes fit only in the adjacent case, as the text says.
- IX §1 (four-cliques in 5-Ore graphs): enumerated all 5-Ore graphs up to order 17 (2, 23, 549 at orders 9,
  13, 17); the lemma holds on all 149 with excess at most 1.
- XII §4 (Ore descent): of the 30 5-Ore graphs of maximum degree 5 up to order 17, the 7 that are not
  low-split graphs never satisfy the section's hypothesis.
- XV §4 (order bound): low-split graphs whose degree-5 vertices induce disjoint cliques of order at most 3
  exist at orders 9, 13, 17 and not at 21.
- X (pure eight groups), weak evidence only: 17,730 random graphs of the stated shape, all 4-colourable.
- III §4: the Kostochka–Yancey constants for k = 5 (p = 5 for Ore, p ≤ 2 otherwise) are right.
- VII §4 (combining two histories into an 8-colouring): read step by step; no gap found at the level at which
  it is written, given the properties it cites from earlier sections.

One inaccuracy found (not a break as far as I can see).
- XV §4 speaks of "both order-seventeen graphs" and of one "other" shape at order 13. There are three graphs
  at order 13 and three at order 17. The third graph at 17 has each of the two leftover lows adjacent to
  three highs from three different pairs; the sentence "each node with its two high members and the
  completing low gives a complete seven" does not apply to it. The inputs listed in XV §1 seem to exclude it
  in one line (the mate of the high would get a sixth neighbour on its side), but the text does not say so.

Not checked. Chapters IV–VIII and XIII–XV: the cost function, labels, permissions, terminal components of
the state graph, the "cap", the matching of terminal pairs and the slot assignment. About 35 pages in which
each step relies on invariants set up earlier. They are statements about a minimum counterexample, so they
cannot be tested on examples; only a line-by-line check or a formalisation can settle them. The static
theorem (IX–XI) is unconditional and self-contained and was tested only at random.

Checks were run on the linked computer; the scripts are in the session, not yet in `research/`.

## 46. Looking for a shorter frame: the unconstrained two-sides division (22 December, about 12:30 PST; first stamped 13:00 by estimate, corrected against the commit time)

Question: is there a quantity on divisions that decreases under one exchange, so that the state-graph
argument of A353 (IV–VIII, XIII–XV) could be replaced by an extremal choice? **None found.** What was found is
a shorter frame in which the objects that block a colouring form a finite list. Nothing here closes a goal.

### (a) The frame (argued; Lovász's partition and Brooks' theorem)

Let G be a minimum counterexample and divide V into sides B, H so that the number of edges inside the sides
is least. No condition on 5-cliques is imposed (A353 requires the sides to be 5-clique-free; that is the
difference).
- C1. Every vertex has at most 4 neighbours on its own side. (With 5 or more it has at most 4 on the other
  side and moving it lowers the count.)
- C2. A component of a side is 4-colourable unless it is a 5-clique (Brooks). So some side has a component
  that is a 5-clique; call such a component a *block*.
- C3. A vertex of a block has its 4 block-mates on its side and 4 or 5 neighbours on the other side.

### (b) The model case: exactly one block K, on side H (argued)

Then B and H − v (v ∈ K) are 4-colourable. For v ∈ K and a 4-colouring β of B, if some colour of β is absent
from the neighbours of v in B, colour v with it and the rest of H with four other colours: G is 8-coloured.
So for every v ∈ K the graph B + v (B together with v and its edges into B) is not 4-colourable. It has
maximum degree 5, and its vertices of degree 5 are v and neighbours of v. Let M_v be a 5-critical subgraph;
it contains v. By Kostochka–Yancey, (lows) − (highs) ≤ 5 with at most 6 highs, so **M_v has at most 17
vertices**; if it is not 5-Ore, at most 14. So the ways a block vertex can be blocked form a finite list 𝓛
of pairs (5-critical graph of maximum degree 5, centre whose closed neighbourhood contains all highs).

The 5-Ore members of 𝓛 (computed from the enumeration of section 45, orders 5–17): K5 with any centre; the
9-vertex graph with centre on its low triangle; one of the five 13-vertex graphs, with a low centre all of
whose four neighbours are high; none at 17. In each, four neighbours of v are pairwise adjacent or forced to
differ: a 4-clique in the first case, and in the second a set {x, z, s, s′} in which x, z are non-adjacent
but forced apart by a 4-clique {a, b, c, d} with x ~ a, b and z ~ c, d. (Members that are not 5-Ore: see (d).)

### (c) The regress (argued)

Let R ⊂ N_B(v) be such a forced-rainbow 4-set and u ∈ R with a colour not repeated on N_B(v). If the
neighbours of u in H − K miss a colour g of the colouring γ of H − K, recolour u with g; then v can take the
old colour of u and the other four vertices of K take the four colours of γ, unless u is adjacent to all of
K. So u is blocked in the same way one level down, with the sides exchanged: (H − K) + u is not
4-colourable, or u completes K to a 6-clique. Repeating, every vertex reached is blocked by a member of 𝓛 on
the opposite side. This is Mozhan's sequence of moves written as recolourings; an exchange of A353 is one
step of it. In the simplest branch every vertex reached lies in two 5-cliques meeting only in it, split 4 + 1
across the division.

### (d) Members of 𝓛 that are not 5-Ore (computed; incomplete above order 11)

Search by a solver over graphs with exact degrees, centre fixed, edge-criticality imposed, on the linked
computer (309 s in all). Four highs: with a low centre, none on 7–10 vertices (exhaustive); with a high
centre, exactly one on 9 vertices, which is **C5[K2] minus a vertex**, and at least one on 10. Six highs
(centre and its five neighbours): none on 7, 8, 10, 11 (exhaustive); at least two on 9; none found on 12, at
least one on 13 and on 14 (time limit 100 s each, so 12–14 are not settled).

So 𝓛 is finite but not small, and it contains the graph that refutes the conjecture one level down
(C5[K2] is 5-regular with no 5-clique and needs 5 colours). In a two-sides frame the failure of the
statement at degree 5 comes back as a local blocker. Any proof in such a frame must exclude it by what G
looks like around it; this is what A353's chapters IX–XI ("static theorem" plus the grouping conditions) are
for, and they cannot be dropped.

### (e) What this is and is not

- Shorter than A353's frame: three lines to the obstruction, and the blocking structures are bounded by one
  application of Kostochka–Yancey, where A353 reaches a bound of 17 only at its last chapter.
- Not a proof and not a decreasing quantity. The regress can close up in a finite graph, and showing that it
  cannot close consistently is the content of the conjecture. The classical difficulty is visible in C3: a
  block vertex of degree 9 has 5 neighbours across, so it cannot be moved at equal cost; A353's constraint
  (5-clique-free sides, own-side degree up to 5) is its way around that.
- The model case assumes a single block. With several blocks one gets "for every choice of one vertex per
  block and every pair of colourings, some chosen vertex is blocked", which is weaker.

## 47. Rabern's partition theorem re-read: one family of frames, a clique lemma, and three blocking graphs (22 December, 13:20 PST, clock checked)

Asked to look for more elegant ways and to re-read Landon Rabern's papers first. **No proof of the conjecture
came out of this round.** What came out: the two routes are two members of one family of divisions that
Rabern's partition theorem already describes; a lemma about least-edges divisions that holds in every member
of the family (the *clique lemma*); and with it, in the two-sides frame with one bad component, the finite
list of §46 shrinks from "at most 17 vertices, not enumerated" to **three graphs**. Labels as usual.

### (a) What was re-read (quoted by paraphrase from the papers)

* **Rabern, arXiv 1202.5855, Theorem 2.1.** A graph G, k ≥ 2 parts, numbers r_1, …, r_k ≥ 2 with
  r_1 + … + r_k ≥ max{Δ(G) + 1 − k, d}. Take a division of V into k parts that minimises
  f = Σ_i (e(V_i) − r_i·|V_i|), and among those one with fewest *obstructions* (a component of G[V_i] that is
  K_{r_i+1}, or an odd cycle when r_i = 2). Then either (1) Σ r_i = d and G has an induced subgraph Q on d + 1
  vertices made of cliques F_1 (r_1 + 1 vertices) and F_i (r_i vertices), with at least two, respectively at
  least one, vertices of degree d in each that are adjacent to all of Q; or (2) there is such a division in
  which every obstruction has all degrees ≥ d and its vertices of degree exactly d are pairwise non-adjacent.
  The engine: a vertex of degree d with exactly r_i neighbours in its own part can be moved to another part
  without raising f.
* **Cranston–Rabern, arXiv 1305.3526, Lemma 4 (Mozhan partitions).** Parts with chromatic numbers r_i ≥ 3,
  Σ r_i = Δ − 1, one special vertex; in a minimum partition the component of the special vertex in its part
  is K_{r_j+1}; a vertex u of that component with exactly r_i neighbours in part i can be moved there, the
  partition stays minimum and u becomes the special vertex; and u has at most r_i + 1 neighbours in part i.
  Their theorems use r_i ∈ {3, 4} and, in two lemmas, three parts.

What these say at Δ = 9 with two parts and 8 colours (**argued** from the quoted statements):

* r = (4, 4) has Σ r_i = 8 = Δ + 1 − k, so Theorem 2.1 applies only with d ≤ 8. Its "movable" vertices are the
  vertices of degree 8. In a 9-regular graph there are none and the theorem says nothing. This is the exact
  place where the partition method stops: with Σ r_i = Δ − 1, a vertex of degree Δ that has r_i neighbours
  on its side has r_j + 1 on the other, and moving it costs 1.
* Chris's *exchange* x ↔ p (§45) is the two-step repair of that cost: move x (cost +1), then move a neighbour p
  of x that has become over-full (cost −1). In Mozhan's language it is a move of the special vertex followed
  by the choice of a new special vertex. So route 2 is a (4, 4) partition argument in which Kostochka–Yancey
  takes the place of Brooks on the side where the special vertex has five neighbours. That is why it has a
  chance where the 2013 method did not: Brooks handles "4 neighbours", Kostochka–Yancey handles "5".

### (b) One family of frames (argued)

Fix r_1 + r_2 = 8 and take a division (V_1, V_2) of a minimum counterexample minimising
f = (e(V_1) − r_1|V_1|) + (e(V_2) − r_2|V_2|). Moving a vertex from V_i to V_j changes f by
(d_j − r_j) − (d_i − r_i), where d_i, d_j count its neighbours on the two sides. Since d_i + d_j ≤ 9 = r_i + r_j + 1,
minimality gives d_i ≤ r_i for every vertex: **each vertex has at most r_i neighbours on its own side.** By
Brooks, G[V_i] is r_i-colourable unless it has a component K_{r_i+1} (for r_i = 1: an edge; for r_i = 2 also an odd cycle). Call such a
component a *block*. G is not 8-colourable, so every least division has a block.

| r | sides | blocks | where it has appeared |
|---|---|---|---|
| (7, 1) | V_2 induces a matching; V_1 has maximum degree ≤ 7 | 8-cliques in V_1; edges in V_2 | route 1: an 8-clique and its contacts; the independent "mark" Z of §39–41 is V_2 |
| (5, 3) | maximum degrees ≤ 5 and ≤ 3 | 6-cliques; 4-cliques | the K6 proof (§3, with (3, 3, 2)) |
| (4, 4) | maximum degree ≤ 4 on both sides | 5-cliques | route 2 without its 5-clique condition (§46) |

So "largest clique" (route 1) and "two sides" (route 2) are not two methods. They are the two ends of one
family, and the lemma below holds along the whole family.

### (c) The clique lemma (argued; tested by computation for (4, 4))

Call a vertex u *full* if it has exactly r_i neighbours on its own side V_i and degree 9.

**Clique lemma.** In a least division, let v be full. Then the neighbours of v on the other side that have
as many neighbours on their own side as that side allows (r_j) all have degree 9 and are pairwise adjacent.

*Proof.* Let v ∈ V_2, so v has r_2 neighbours in V_2 and r_1 + 1 in V_1. Let p ∈ V_1 be a neighbour of v with
r_1 neighbours in V_1. (1) If d(p) = 8, then p has r_2 neighbours in V_2 and moving p changes f by 0; now v has
r_2 + 1 neighbours on its side and r_1 on the other, and moving v changes f by −1. Contradiction. (2) Let p, w be
two such neighbours, both of degree 9, not adjacent. Move v to V_1: +1. Now p has r_1 + 1 neighbours on its
side and r_2 on the other; move p: −1. Now w still has r_1 + 1 neighbours on its side (v arrived, p left but
is not a neighbour) and r_2 on the other (v left, p arrived but is not a neighbour); move w: −1. Total −1.
Contradiction. ∎

Write X(v) for that set of neighbours. Consequences: {v} ∪ X(v) is a clique; for p ∈ X(v) the *exchange*
(v and p both change sides) keeps f, so the division after an exchange is again least, and v, p are full in it.

Compare Rabern's alternative (2): the movable (low) vertices of an obstruction are pairwise *non*-adjacent.
The clique lemma is the matching statement for vertices of full degree: across the division, and with
adjacency in place of non-adjacency.

Test for (4, 4): 77 random graphs with degrees ≤ 9 on 14–16 vertices, every least-edges division found by
exhaustion (220 divisions), 830 full vertices, 150 pairs inside sets X(v): 0 non-adjacent pairs, 0 members
of degree below 9. Script `research/blockers/cut_clique_lemma_check.py`. Not in Lean. For a Lean proof the
useful identity is: flipping a set F changes the number of ordered adjacent pairs on a common side by
2·(A − B), where A counts pairs (u ∈ F, x ∉ F, adjacent, different sides) and B the same with equal sides;
for F = {v, p, w} above A ≤ 3 + 4 + 4 and B = 4 + 4 + 4.

### (d) A Brooks-type statement one step up (computed + quoted + argued)

**Proposition.** Let F be a connected graph in which every vertex has degree at most 4, except for a set of
pairwise adjacent vertices of degree 5. Then F is 4-colourable unless F contains K5, or F is one of two
graphs: **C5[K2] minus a vertex** (9 vertices, 20 edges) or the graph **Γ** on 10 vertices below.

Γ: a 4-clique {a1, a2, a3, c} and a 4-clique {d1, d2, d3, d4}; two more vertices b1, b2, each adjacent to
a1, a2, a3; and the four edges c–d1, c–d2, b1–d3, b2–d4. (22 edges; degree-5 vertices a1, a2, a3, c.)

*Proof.* Let M be a 5-critical subgraph of F. A vertex of degree 5 in M has degree 5 in F and all its edges in
M, so the degree-5 vertices of M ("highs") are pairwise adjacent in M. If M ≠ K5 it has no 5-clique, so there
are h ≤ 4 highs; 2e(M) = 4n + h forces h even. Kostochka–Yancey (quoted): e(M) ≥ (9n − 5)/4, and
e(M) ≥ (9n − 2)/4 if M is not 5-Ore. So n ≤ 2h + 5, and n ≤ 2h + 2 if M is not 5-Ore. For h = 0, Brooks
gives K5. For h = 2: n ≤ 9; exhaustive search at n = 6, …, 9 finds no graph (the only candidate, Rabern–
Kostochka–Stiebitz's O_5, has its two highs non-adjacent). For h = 4: 5-Ore graphs have 5, 9, 13, …
vertices; all 23 5-Ore graphs on 13 vertices were generated, 5 have maximum degree 5, and in none are the four
highs pairwise adjacent (edges among them: 4, 2, 2, 1, 1). Not 5-Ore: n ≤ 10; exhaustive search at
n = 7, 8, 9, 10 finds none, none, C5[K2] minus a vertex, Γ. (Cross-check of the bound: the search at n = 11
is also exhaustive and finds nothing; at n = 12 it stopped at its 240 s limit with nothing found, so above
11 the list rests on the quoted bound.) In both graphs every vertex already has its full degree, so M = F. ∎

Scripts: `research/blockers/clique_blockers.py` (SAT with lazy refutation of 4-colourable candidates; 2 s),
`research/blockers/ore_filter.py`. Both graphs are 5-critical (checked: not 4-colourable, 4-colourable after
deleting any vertex), have 9n − 4e = 1 and 2, and 32 and 24 automorphisms.

Two remarks. (1) C5[K2] minus a vertex is the footprint of the degree-8 counterexample C5[K3] ⊇ C5[K2]: the
list had to contain it, by the uniformity test of §34. (2) The proposition sits next to the theorem of
Kostochka–Rabern–Stiebitz quoted in 1202.5855 (vertex critical, χ ≥ Δ ≥ 5, high vertices pairwise
non-adjacent ⇒ K_χ or O_5): there the highs are independent, here they form a clique. Whether the
proposition is in the literature was not checked.

### (e) The one-block lemma in the two-sides frame (argued, on (c), (d) and one Lean lemma)

**Lemma.** Let G be a minimum counterexample and (B, H) a division with fewest edges inside the sides.
Suppose the two sides together have exactly one 5-clique component K, in H. Then for every v ∈ K:

* **(type K)** v has four pairwise adjacent neighbours in B, so v lies in a second 5-clique across the
  division; if d(v) = 8 these four form a whole component of G[B]; or
* **(type C)** d(v) = 9 and the component of v in G[B + v] is C5[K2] minus a vertex or Γ, with v one of its
  four degree-5 vertices.

In type C write T for the four degree-5 vertices of that component M and W = B + v. Then: (1) M is a whole
component of G[W], and for each t ∈ T the division (W − t, V − W + t) is again least with exactly one block;
(2) each t ∈ T has exactly four neighbours outside W, and they form a 4-clique A_t that is a whole component
of G[V − W] (for t = v, A_v = K − v); (3) the four cliques A_t are not all the same.

*Proof.* B has no block, so G[B] is 4-colourable; H − v is 4-colourable (K − v is a 4-clique, the other
components are not blocks). So G[B + v] is not 4-colourable (Lean: `exists_bad_side`), and the component F of
v in G[B + v] is not 4-colourable. In F every vertex has degree ≤ 4 except v and those neighbours of v with
four neighbours in B, i.e. X(v). If d(v) = 9, v is full and {v} ∪ X(v) is a clique by (c); apply (d). If
d(v) = 8, part (1) of the proof of (c) shows every B-neighbour of v has at most 3 neighbours in B, so F has
maximum degree 4 and Brooks gives K5. A 5-clique in F contains v (B has maximum degree 4 and no block): type K.
Type C, (1): shown in (d); the three other highs lie in X(v), and an exchange keeps the division least; after
the exchange v ↔ t a block must exist and must contain t or v; a block containing v would be v with its other
four B-neighbours, which lie in M, a 5-clique inside M: impossible. So the block is t with its four
neighbours outside W, which gives (2). (3): if all four A_t are equal to A, then T ∪ A is an 8-clique. In both
graphs some degree-4 vertex of M has two neighbours in T (C5[K2] minus a vertex: four such; Γ: b1, b2 have
three). It lies outside the 8-clique and has two neighbours in it, against `le_one_of_eight` (Lean). ∎

So in the one-block case the blocking structures of §46 ("at most 17 vertices") are: a second 5-clique, or
one of two explicit graphs on 9 and 10 vertices. The 5-Ore members listed in §46 (the 9-vertex graph and the
13-vertex graph) are excluded by the clique lemma.

### (f) What this does not do (negative results, stated plainly)

1. **Several blocks.** The lemma assumes one block. With several, G[B] may itself contain a block and the
   first line of the proof fails. Rabern's proof of Theorem 2.1 handles several obstructions by a chain of
   moves that ends when a component is used twice; the analogue with exchanges in place of moves was not
   carried out. This is the same difficulty that Chris's cost function and state graph address (route 2,
   lines 7–10).
2. **The one-block case is not closed.** Type K hands the question to the other side (a 5-clique across the
   division), type C to the components A_t, and the blocking propagates as in §46. No contradiction was
   reached. The facts in Lean about cliques (`le_one_of_eight`, `no_two_over_seven`) kill only the case
   "all four A_t equal"; a 7-clique T′ ∪ A with outside vertices seeing two or three of its vertices is not
   excluded by anything we have, and the classification of d1-choosable joins does not help (a clique plus
   one outside vertex is always one of its exceptions).
3. **A frame that looked shorter and is not.** Take V_1 a *largest* 4-colourable set and H = G − V_1. Then every
   v ∈ H sees all four colours in every 4-colouring of V_1, H has maximum degree ≤ 5 and is not 4-colourable,
   each colour class I satisfies a Hall-type condition (|N(Y) ∩ I| ≥ |Y| for independent Y ⊆ H), and
   exchanges keep V_1 largest. But all of this follows from "V_1 largest" alone and so holds in 8-colourable
   graphs in which the complement of a largest 4-colourable set is not 4-colourable (the one-colour analogue:
   in a double star the largest independent set is the leaves, and what is left is an edge). So these facts
   cannot give a contradiction without using non-8-colourability on other divisions. Recorded as a dead end.
4. **No decreasing quantity** was found this round either.

### (g) Next jobs

1. Lean: the clique lemma (flip identity in (c)), then the own-degree bound; both are elementary and
   need nothing outside Mathlib.
2. The same classification one frame over: 8-critical graphs of maximum degree 8 whose degree-8 vertices
   form a clique (frame (7, 1), blocks that are edges). Kostochka–Yancey bounds the order by 15.
3. Several blocks: write Rabern's chain argument with exchanges; the target statement is "either a dense
   configuration on few vertices, or a least division in which every block vertex is of type K with X(v)
   empty".
4. One block: a finite analysis of type K against the Lean facts about cliques.

## 48. The clique lemma in Lean; the frame with 7 + 1 colours; where the degree-8 counterexample sits (22 December, 13:45 PST, clock checked)

Asked to keep pushing after §47. **No proof of the conjecture.** Three things: the clique lemma and the
own-degree bound are now in Lean; in the frame with 7 + 1 colours the classification behind the one-block
lemma has no exceptional graph at all; and the degree-8 counterexample C5[K3] turns out to sit at one precise
place in that frame, *two blocks that block each other*, which says what a proof at 9 has to exclude.

### (a) Lean: least divisions (proved)

`proofs/k7-minimum-additions/Cut.lean`, Mathlib only, namespace `BK9.Cut`. A division is `s : V → Bool`, the
budgets are `r : Bool → ℕ`, `own G s u` and `oth G s u` count the neighbours of u on its own and on the other
side, `cost G r s = Σ_u (own G s u + 2·r(!s u))` (twice Rabern's quantity plus a constant), and
`Least G r s` says no division has smaller cost.

* `cost_swap`: the exact change of the cost when one vertex changes sides (any graph, any budgets).
* `own_le`: if r true + r false = 8 and all degrees are ≤ 9, then in a least division `own G s u ≤ r (s u)`.
  (S2 of the route 2 page.)
* `cross_degree`: two adjacent vertices on different sides, each with a full own side, have degree 9.
* `cross_adj`, **the clique lemma**: if v has a full own side, two neighbours of v on the other side that
  also have a full own side are adjacent. (S4. No assumption on the degree of v is needed.)

Konigsberg `865c394`, workflow "check Cut.lean", run 51176129589: compiles, 4 theorems audited, axioms
`propext`, `Classical.choice`, `Quot.sound`, no `sorry`. The statements hold for every pair of budgets with
sum 8, so for 4 + 4 and for 7 + 1 alike.

### (b) The classification for 7 + 1 colours has no exception (computed + quoted)

**Proposition 8.** An 8-critical graph of maximum degree 8 whose degree-8 vertices are pairwise adjacent is K8.
Hence: a connected graph with all degrees ≤ 7, except for a clique of degree-8 vertices, is 7-colourable
unless it contains K8.

*Proof.* Let M ≠ K8 be such a graph with h vertices of degree 8; they form a clique, so h ≤ 7. 2e = 7n + h.
Kostochka–Yancey (quoted): e ≥ (54n − 40)/14, and e ≥ (54n − 26)/14 if M is not 8-Ore. 8-Ore graphs other
than K8 have 15, 22, … vertices; the basic bound gives n ≤ (7h + 40)/5 < 22, and the 8-Ore graphs on 15
vertices are compositions of two copies of K8, in which the two ends of the deleted edge get degrees 6 + a
and 13 − a for some 1 ≤ a ≤ 6, so one of them exceeds 8. So M is not 8-Ore, n ≤ (7h + 26)/5 ≤ 15, and
7n + h is even. That leaves
(n, h) ∈ {(15,7), (13,7), (11,7), (9,7), (12,6), (10,6), (11,5), (9,5), (10,4), (9,3)}. Exhaustive search in
each case: no graph (the largest case, (15,7), took 123 s and 15,268 candidates). ∎

Checks: the same code finds K8 at (8,0) and, with k = 5, C5[K2] minus a vertex at (9,4). Independent of the
refined bound, the cases (9,1), (10,2), (11,3), (12,4), (13,5), (14,6) allowed by the basic bound alone are
also exhaustive with no graph; the three remaining such cases (15,5), (16,6), (17,7) were started and stopped
unfinished (the first is the 8-Ore case excluded above by hand). The proposition also follows from §33(d) (the only 8-critical graphs of maximum
degree 8 on at most 15 vertices are K8 and C5[K3], and C5[K3] is 8-regular). Script
`research/blockers/clique_blockers_k.py`.

So the family of §47(b) now reads: for 4 + 4 colours the blocking graphs are K5 and two exceptions; for
7 + 1 colours there is only K8.

### (c) The frame with 7 + 1 colours (argued, on (a), (b), Brooks)

Let (V_1, V_2) be least for the budgets 7 + 1. By `own_le`, V_2 induces a matching and G[V_1] has maximum
degree ≤ 7. Blocks are the 8-clique components of G[V_1] and the edges inside V_2.

**Edge-block lemma.** Let u ∈ V_2 have a neighbour u′ in V_2. If G[V_1 + u] is not 7-colourable and the
component of u in it contains no block of V_1, then u lies in an 8-clique whose other seven vertices are in V_1.

*Proof.* Let F be that component. A vertex w ≠ u of F has degree ≤ 7 in F unless it is a neighbour of u with
7 neighbours in V_1. If d(u) = 9, u has a full own side (one neighbour, u′), so by `cross_adj` those
neighbours are pairwise adjacent, and with u they form a clique of degree-8 vertices; Proposition 8 gives a
K8 in F. If d(u) = 8, `cross_degree` shows no neighbour of u has 7 neighbours in V_1, so F has maximum degree
7 and Brooks gives K8. The K8 contains u, since F contains no block of V_1. ∎

Consequences.

1. *One block.* If a least division has exactly one block and it is an edge uu′ in V_2, both ends lie in
   8-cliques. These are different and so disjoint (`eight_cliques_disjoint`): two 8-cliques joined by the
   edge uu′, the setting of §42–44.
2. *Case B (no 8-clique).* G[V_1] is 7-colourable in every least division, the blocks are exactly the edges
   inside V_2, and **G[V_1 + u] is 7-colourable for every end u of such an edge.** So one block is impossible:
   every least division has at least two edges inside V_2. More: choose one end from each edge, U the set of
   chosen ends. V_2 − U is independent, so G[V_1 ∪ U] is not 7-colourable, and every 8-critical subgraph M of
   it contains at least two vertices of U.
3. *Size of such an M.* If M contains k vertices of U, then |M| ≤ 12.6·k + 8: Kostochka–Yancey gives
   Σ(deg_M − 7) ≥ (5|M| − 40)/7, each chosen end contributes at most 1, and a vertex of V_1 contributes at
   most its number of neighbours in U, in all at most 8k. A vertex of V_1 with 7 neighbours in V_1 has at
   most one neighbour in U (its two neighbours in V_2, if both are ends of edges, are the two ends of one
   edge, by `cross_adj`). For k = 2 all degrees in M are ≤ 8, M has at most 16 vertices of degree 8, and
   |M| ≤ 30; with the refined bound |M| ≤ 27 (M is not 8-Ore: by induction on the composition every 8-Ore
   graph other than K8 has a vertex of degree ≥ 9), and |M| ≥ 17 by §35 and §33(c).
4. *Exchanges do not change the number of blocks in Case B*: after exchanging u with a neighbour p ∈ V_1 that
   has 7 neighbours in V_1, the edge uu′ is replaced by one edge at p. So the blocks move but are neither
   created nor destroyed, and a least division with fewest blocks has all block ends of degree 9.

### (d) Where the degree-8 counterexample sits (computed)

C5[K3] (8-regular, not 7-colourable, largest clique 6) with the budgets 6 + 1. By exhaustion over all 2^15
divisions: 180 least divisions; **every one has exactly two edges inside V_2**, V_1 of maximum degree 6 and
6-colourable. In a sample division: each single end can be added to V_1 and the result is 6-colourable; the
full neighbours across of each end are pairwise adjacent (the clique lemma, as it must be); and for each of
the four choices of one end per edge, V_1 plus the two ends is **not** 6-colourable (it is the 13-vertex blow-up
of C5 with parts 2, 3, 2, 3, 3). Script `research/blockers/c5k3_least_divisions.py`.

So one degree down, everything in (c) holds and the obstruction is exactly: two blocks, each harmless alone,
that block each other. The same experiment with the budgets 4 + 3 (script
`research/blockers/c5k3_least_divisions_43.py`): 75 least divisions, 45 with exactly one block (a 4-clique on
the 3-colour side) and 30 with two; in the one-block divisions every block vertex is of type K of §47(e) (it
lies in a 5-clique across), and the exceptional graphs of §47(d) do not occur. So for 4 + 4 colours the
pattern to exclude at degree 9 is: one block, all of whose vertices lie in a second clique across. By the uniformity test (§34), the step that separates 9 from 8 has to be here:

> **(P2 and beyond)** In a minimum counterexample without 8-clique, for some least division with 7 + 1
> colours and some choice of one end per edge inside V_2, the graph G[V_1 ∪ U] has no 8-critical subgraph.

For two ends this is a statement about 8-critical graphs M of maximum degree 8 on 17 to 27 vertices whose
degree-8 vertices lie in two clusters (an end with its full neighbours, a clique; plus common neighbours of
the two ends). One degree down the 13-vertex blow-up is such a graph; at degree 8 a blow-up of C5 with
maximum degree 8 that needs 8 colours has all parts equal to 3 (any three consecutive parts sum to at most
9, and the five parts to at least 15), so the analogue does not exist among blow-ups. Not proved in general.

### (e) Not done

* (P2) and its versions for more ends. This is the open content of Case B in this frame; it is a restricted
  form of the open classification of 8-critical graphs of maximum degree 8 (§33), restricted to graphs
  whose high vertices are confined to the neighbourhoods of few independent vertices.
* Case A in this frame beyond consequence 1.
* The one-block case for 4 + 4 colours (§47(e)) is still open, and so are several blocks there.

### (f) Next jobs

1. (P2) by search at orders 17 to about 22 with the cluster structure imposed; and by hand, using that
   M minus the two ends has maximum degree 7.
2. Lean: the edge-block lemma needs Brooks' theorem and Proposition 8; neither is in Mathlib. Proposition 8
   could enter as a hypothesis first.
3. For 4 + 4 colours: exclude at degree 9 the pattern found in (d), one block with every vertex of type K.
