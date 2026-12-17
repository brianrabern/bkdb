# Referee report, round 4: σ-free C1, Lemma A, Lemma A′, Theorem P (2026-12-17)

Scope: `research/swap/twinall/ADJACENT.md`. No existing file edited, nothing committed. Peak memory about 200 MB,
one job at a time.

**Bottom line.** All four statements are correct; I could not break Lemma A. No counterexample in 12.9 million
size-maximum partitions of 309 vertex-critical graphs. The test of Lemma A is not vacuous (31.3 million applicable
pure pairs, all adjacent, against 22.8 million non-adjacent pure pairs in the control), but for **σ-minimum**
partitions with a cycle of length ≥ 5 it is vacuous: all long-cycle evidence comes from size-maximum partitions
that are not σ-minimum.

## Part 1: reading

| Statement | Verdict |
| --- | --- |
| §1, C1 for every size-maximum partition | correct |
| Lemma A | correct |
| Lemma A′ (criterion and the "in particular") | correct |
| Theorem P | correct; the Structure-Lemma step uses own-degree 2 of each twin, so the K3 hypothesis is needed twice |
| `tt` option in twinall.py | matches Lemma A′'s "in particular"; sound |

### §1
Moving x ∉ S3 ∪ {v} into S3 leaves a subgraph in its old part, so the result is admissible iff G[S3 + x] is
bipartite. Maximality of |S3| alone excludes that. σ plays no role. Correct, as is the caution that Lemma S and
Lemma 4 are not of this kind.

### Lemma A, point by point
1. **Admissibility of (z⁺; …).** Placement: y → S3″, z → P″, x_y, x_z → S3″, z⁺ uncoloured, everything else stays.
   Exactly one uncoloured vertex. |S3″| = |S3| − 2 + 3.
   * z can be made the uncoloured vertex (S3 − z + y is bipartite because D − z is a path), so z has ≥ 3 neighbours
     in each 3-part; with 2 on D and degree ≤ 9 its profile is (4,3), (3,4) or (3,3).
   * Both twins in one part P: |N_P(z)| ≤ 4, minus two twins, ≤ 2.
   * Twins in different parts: some part has exactly 3 neighbours of z, and it contains one twin: 2 left.
   * deg z = 8: profile (3,3); either case leaves ≤ 2 (in fact ≤ 1 or 2). Covered.
   * P − twins + z is 3-colourable (colour z last). The other 3-part only loses vertices.
2. **Bipartiteness of S3″.** Edges at the three new vertices, from the hypotheses only:
   * y: its S3-neighbours are exactly z, z⁺ (D is a 2-regular full component of G[S3 + y]); both are removed.
     y ~ x_y and y ~ x_z (a twin of z is adjacent to z's cycle-neighbour y).
   * x_y: neighbours in S3 ∪ {y} are exactly y, z, z⁺ (twin + pure); only y remains.
   * x_z: neighbours in S3 ∪ {y} are exactly z, y, z⁻; y and z⁻ remain (z⁻ only if |D| ≥ 5).
   * possibly x_y x_z.
   Without that edge the new vertices form the path x_y – y – x_z (– z⁻), attached to the old bipartite graph at one
   vertex at most. Bipartite. So the edge exists.
   "Pure" as defined (no other neighbour in S3 ∪ {y}) is exactly what is needed: it excludes neighbours in S3 off D,
   and the twin definition already fixes the neighbours on D, so x_y ≁ z⁻ and x_z ≁ z⁺ when |D| ≥ 5.
3. **Triangle.** z⁻ = z⁺ is removed; the new vertices form an isolated path x_y – y – x_z. Same conclusion.
   Here "twin of y" and "twin of z" are the same notion (adjacent to all of D), so the lemma says: any two outside
   vertices that are joined to an active triangle and have no other S3-neighbour are adjacent. The two twins must
   be distinct vertices; the statement should say so for |D| = 3.
4. **What is used.** |S3| maximum (not σ, not c); D an odd cycle that is a full component of G[S3 + y]; degree ≤ 9
   and criticality (for the placement of z). No club hypothesis, no ω, no move rule. The lemma holds in every
   size-maximum partition in which the component of the uncoloured vertex is such a cycle.

### Lemma A′
Same partition; admissibility does not use purity. With x_y ≁ x_z the tree x_y – y – x_z forces x_y and x_z into one
colour class, so S3″ is bipartite iff in every component of S3 − z − z⁺ all attachment points lie in one class.
Hence non-bipartite iff some component holds two attachment points at odd distance. Correct.
"In particular": z⁻ lies in D − y − z − z⁺, the extras lie off D, and D is a full component, so with at most one
extra no component holds two attachment points. Correct. For |D| = 3 the point z⁻ is not in S3 − z − z⁺ and must be
dropped from the list; the conclusion is unaffected.

### Theorem P
* "All twins in one 3-part" is the first paragraph of the Structure Lemma (checked in round 3). It applies Lemma S
  to each twin and needs σ′ − σ = d(q) − 2 − d_own(x) < 0, i.e. **d_own(x) ≥ 2**. A K3 component gives exactly 2.
  It also needs σ-minimality, so "size-first" in the statement is necessary, not just size-maximum.
* Lemma A for y = c_i, z = c_{i+1} (any cycle vertex can be the uncoloured one): x_i ~ x_{i+1} for 1 ≤ i ≤ L − 2.
  Same part and adjacent, so same component; x_1, x_2, x_3, x_4 would share a K3 component. L ≥ 5 gives four
  distinct twins. Correct. The K3 hypothesis is used here a second time (a component with three vertices).
* Static indeed: Δ = 9, criticality, Π-minimum. No S3F, no ω ≤ 5, no moves.
* Round-3 brute force: the unique club structure allowed by the hand facts is {x1}, {x2,x3}, {x4,x5}, …, {x_{L−1}}.
  x1 and x2 are in one part and not mates, so Lemma A kills it; `structure_A.py`: 0 structures survive for
  L = 5, 7, 9, 11. Agrees with the reported `pure,named,tt` INFEASIBLE.
* Scope, as the note says: pure twins only. The first refill (C4) is a type B twin that need not be pure.

### Conflict with known structures
K9: consistent. In the data (Part 2) no pair of pure twins of consecutive cycle vertices is non-adjacent in any
size-maximum partition, including the pairs for which the lemma is silent. I found no structure that conflicts.

## Part 2: computation

`enum3.cpp` streams every admissible partition with |S_t| maximum (any σ) and tests it in C++; `run4.py cross`
re-implements all tests in Python on 54 small instances: all counters identical.
Data: 39 named, 150 structured, 120 random vertex-critical graphs; 811 (graph, r) instances; t = the first 2-part.
Size-maximum partitions: 133,883 σ-minimum and 12,728,412 not σ-minimum.

### (a) σ-free C1
| | tests (partition, x) | violations |
| --- | --- | --- |
| size-maximum, σ not minimum | 136,433,813 | 0 |
| size-maximum, σ minimum | 1,096,584 | 0 |
| control: partitions with |S_t| one below the maximum | 10,751,914 partitions | 3,275,248 have a C1 failure |

### (b) Lemma A, general form
Setup: |S_t| maximum, v = y with exactly two neighbours in S_t, component of v in G[S_t + v] an odd cycle D.
Twins and purity as in ADJACENT.md §2, with any part ≠ t allowed for the twins. Placement condition: some part
P ≠ t has |N_P(z) − {x_y, x_z}| ≤ r_P − 1. Pairs are ordered (choice of z, x_y, x_z).

| cycle length | partitions with such a cycle | pure pairs, lemma applies | adjacent | pure pairs, lemma silent | adjacent |
| --- | --- | --- | --- | --- | --- |
| 3, σ minimum | 24,027 | 499,976 | 499,976 | 20,752 | 20,752 |
| 3, σ not minimum | 1,270,512 | 17,491,112 | 17,491,112 | 1,122,496 | 1,122,496 |
| 5, σ minimum | 7,650 | **0** | – | 2 | 2 |
| 5, σ not minimum | 1,841,270 | 13,321,832 | 13,321,832 | 1,178,388 | 1,178,388 |
| ≥ 7 | 7,512 | **0** | – | 0 | – |

Counterexamples: 0. The length-5 pairs come from 170 instances on 71 graphs (C5 blow-ups, 9.2 million in
C5[4,3,4,3,3] alone, and many structured and random graphs).
Control, same test on partitions that are **not** size-maximum: 246,650,556 applicable pure pairs on triangles, of
which 22,817,086 are non-adjacent; 7,790 on 5-cycles, of which 6 are non-adjacent. So the test can fail and does
not in size-maximum partitions.

### (c) Lemma A′
| | pairs, lemma applies | result |
| --- | --- | --- |
| exactly one extra neighbour ("in particular"), triangles | 2,062,412 | all adjacent (control: 3,496 of 26,540 non-adjacent) |
| ≥ 2 extras, non-adjacent: full parity criterion, triangles | 8,087,988 | criterion holds in all (control: fails 5,120 times) |
| impure pairs on cycles of length ≥ 5 | **0** | vacuous |

### Vacuous or weak
* Lemma A on σ-minimum partitions with |D| ≥ 5: no applicable pair. On |D| ≥ 7: none at all.
* Lemma A′ on |D| ≥ 5: none.
* Theorem P: no graph test (needs Δ = 9); reading and the combinatorial check only.
* Many applicable pairs are clone-like (vertices of one blow-up class); the control shows the test is not
  automatically true, but the examples are not diverse.

## Files (`/home/claude/bkdb/research/swap/agents/referee/`)
`enum3.cpp`, `run4.py`, `structure_A.py`, `run_all4.sh`; outputs `cross4.out`, `named4.out`, `struct4.out`,
`random4.out`, `structure_A.out`, `rows4_*.json`.
