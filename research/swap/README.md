# Swap lemmas: Landon Rabern's destroy-lemma argument in Mozhan partitions (2026-12-16)

**Source.** Rabern, *Destroying non-complete regular components in graph partitions* and thesis §"Destroying incomplete
components in vertex partitions" (Lemma `HeightFunctionLemma`; archive `Research/thesis/VertexShuffle.tex`).
In a degree-constrained partition minimising (f, c, h) he moves vertices out of incomplete regular components, always
choosing a mover not adjacent to the last arrival. The first time a *leftover component* A_s − x_s is re-entered by
x_t, he puts x_t in **without** taking x_s out; their common neighbour z then has one neighbour too many, and
ejecting z lowers f. That kills long odd cycles in a 2-part. A long odd cycle re-entered at the place a vertex
left is exactly a path-club re-entry, the open case of Lemma 9′ (docs/STATUS.md §2).

His argument lives in degree-constrained partitions; the K6 programme lives in Mozhan partitions (parts are unions of
colour classes of an 8-colouring of G − v; σ = number of edges inside parts). Below is the port. Status of everything
here: **argued** (written this session, no second reading). `bookkeeping.py` checks the σ arithmetic of Lemma 2 on
16,780 random graph/partition instances (0 mismatches). `validate.py` checks F6 and Lemma 2 on all 324 minimum
(3,2,2)-partitions of C5[K3]: no violation, but Lemma 2's hypothesis never occurs there, so that test is vacuous for it.

Setting: G 9-critical, Δ = 9; an *admissible* partition is (v; S1, S2, S3) with S_i a partition of V − v,
χ(G[S1]), χ(G[S2]) ≤ 3, χ(G[S3]) ≤ 2. σ = Σ ||G[S_i]||. Minimum = σ minimum; all partitions in a
Cranston–Rabern move sequence are minimum.

## Lemma 1 (component types are invariant; a second potential is free)

Along any move sequence the multiset of isomorphism types of the components of G[S1], G[S2], G[S3] never changes.
In particular c = number of components is invariant.

*Proof.* A step replaces the active vertex v by another vertex u of the active component A (a K4 or an odd cycle,
CR Lemma 4(1)) and may re-home u. The parts of V − u differ from those of V − v only in A − v becoming A − u, and
these are isomorphic (K3, or a path of the same length). ∎

*Consequence.* Start from a minimum partition that also minimises c among minimum partitions (Rabern's lexicographic
(f, c) in this setting). Then every partition of the sequence is (σ, c)-minimum: **every admissible partition has
σ ≥ σ_min, and if σ = σ_min then c ≥ c_min.** (An admissible partition with σ = σ_min is CR-minimum after homing its
active vertex: that vertex has ≥ r_i neighbours in every part and degree ≤ 9, so two parts have exactly r_i.)
Any other move-invariant quantity can be used the same way.

## Lemma 2 (two-for-one swap)

Let x be a vertex of the active K4 (in a 3-part) with exactly two P3-neighbours z, z′; so z, z′ are the ends of a
path component Z of G[P3] and d_{P3}(z) = 1. Let y ∉ P3 ∪ {x}, in the 3-part P_a, and put
q = d_{P3 − z}(y) + [x ~ y]. If q ≤ 1 then d_{P_a − x}(y) ≤ q.

*Proof.* Take z as the new active vertex and move both x and y into P3: parts (P_a − y, P_b − x − y, (P3 − z) + x + y).
The 3-parts are subgraphs of 3-colourable graphs (x was active). In (P3 − z) + x + y, x has the single neighbour z′
in P3 − z, and y is pendant or isolated (on x if x ~ y, else on its ≤ 1 neighbour), so the part is bipartite.
σ′ − σ = −d_{P_a − x}(y) − d_{P3}(z) + d_{P3−z}(x) + q = q − d_{P_a−x}(y) ≥ 0. ∎

So a vertex of a K3 club or K4 outside P3, not adjacent to x, has at least two neighbours in P3 − z, for each end z.

## Lemma 3 (the tie is broken by c)

Assume the partition is (σ, c)-minimum. Let x, z, z′, Z be as in Lemma 2, y ∉ P3 ∪ {x}, y ≁ x, with exactly two
neighbours in its own part (other than x), which are adjacent to each other. Then y does not have exactly two
neighbours u1, u2 in P3 − z lying in different components of G[P3 − z].

*Proof.* The partition of Lemma 2 is admissible (y joins two components, no cycle), σ′ − σ = −2 − 1 + 1 + 2 = 0, and
c drops by one: removing y leaves its own component connected, Z − z stays connected, x is pendant, and y merges two
components of P3 − z. That contradicts c-minimality. ∎

## Slot Lemma

Run a move sequence from a (σ, c)-minimum partition with the rule that each vertex moves at most once. At time s let
the active component be an odd cycle D of P3 (a triangle is allowed), let y ∈ D leave for a 3-part, and let z, z′ be
its neighbours on D, so Z = D − y is the leftover path. Let x be the first vertex to enter Z afterwards (necessarily
at z, z′). Then **x ~ y, or at least two neighbours of y have entered P3 since y left** (d_{P3}(y) ≥ 4 at that time).

*Proof.* When x is about to enter, y is in a K3 club (or in the active K4 with x, and then x ~ y). When y left, its
P3-neighbours were exactly z, z′. Z has not changed since, so every other current P3-neighbour of y lies outside Z;
let W be the set of them. Suppose x ≁ y. If W = ∅, Lemma 2 gives 2 ≤ 1. If W = {w}, then y's neighbours in P3 − z are
z′ and w, in different components, contradicting Lemma 3. ∎

This holds for K2 clubs as well as path clubs.

## What it does to Lemma 9′

Exhausting a path club on 2k vertices needs 2k refills of vacated slots, and each refill (x_j, y_j) must satisfy
x_j ~ y_j (**E1**) or |W_j| ≥ 2 (**E2**). Neither is excluded yet:

* E1, with y_j having no new P3-neighbour: x_j, y_j, z, z′ span two triangles on the edge x_j y_j. The natural swap is
  two-for-two (x_j, y_j in as a K2 component; z, z′ out), which needs a home for one of z, z′; the Rotation Lemma
  gives that vertex ≥ 3 neighbours in each candidate home, so validity is not automatic. Open.
* E2: two neighbours of y_j must enter P3 between its exit and the refill; each is an arrival with profile (3,4,2).
  F6 limits this when y_j has degree 8. Open.

Rabern's own rule (the next mover is not adjacent to the last arrival) has not been imposed on the cycle steps yet;
in his proof it is what makes the bookkeeping between s and t work, and it is the obvious next thing to try on E1.

## Engines

`research/pathclub/eng.py` flags (env via `pc.run`): `swap` (`SWAP=1`, Lemma 2 at every K4 state with named ends),
`f6` (`F6=1`, single-vertex minimality), `slot` (`SLOT=1`, Slot Lemma for the final refill: x refills vL's slot).
See docs/STATUS.md status log for runs. Caveat: that engine lets unnamed neighbours change part freely between states,
so it can satisfy "d_{P3}(y) ≥ 4" at no cost; the lemmas bite fully only where the arrivals are named.
