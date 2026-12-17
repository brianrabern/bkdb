# Referee report: swap lemmas of 2026-12-16

Scope: `research/swap/README.md` (Lemma 1, 2, 3, Slot Lemma), `research/swap/SAFE_SLOT.md` (Lemma 4, Cor. 4.1, 4.2,
Lemma 5), `research/static/README.md` (F6), `research/pathclub/analysis/ROTATION.md` (Rotation Lemma).
Independent reading plus independent code (nothing reused from the repo). No existing file edited, nothing committed.

**Bottom line.** No error found. Every proof checks line by line; 0 violations in 349,237 σ-minimum partitions of 649
real vertex-critical graphs. Four statements need a wording fix or carry a superfluous/unstated hypothesis (listed
below). Two things remain computationally untested: the strict (3,3,2)-shape antecedent of Lemma 2 never occurs, and
the Slot Lemma's `x ≁ y` branch and Cor. 4.2 never occur in any simulated move sequence.

One source caveat: arxiv.org was blocked from this sandbox, so Cranston–Rabern §2 was not re-read. Definitions were
taken from the repo's docs; CR Lemma 4(1) for r = 2 was re-proved here (below) and checked by machine.

## Part 1: reading

Convention used throughout (the README's): partition = (v; S_1, S_2, S_3) of V − v, the special vertex is in no part,
σ and c are computed on the S_i. All statements are correct **in this v-free form**; "P_b − v" etc. is automatic.

| Statement | Verdict |
| --- | --- |
| CR Lemma 4(1) with r_j = 2 (used everywhere) | correct; re-proved, valid for every r_j ≥ 1 and every Δ |
| Lemma 1 (type invariance) + Consequence | correct (v-free form only; "two homes" uses Δ ≤ 9) |
| Lemma 2 (two-for-one) | correct; "active K4 in a 3-part" is not needed |
| Lemma 3 (tie broken by c) | correct |
| Slot Lemma | correct |
| Lemma 4 (one-for-one) | correct; c-minimality is genuinely needed for the tie clause |
| Corollary 4.1 | correct |
| Corollary 4.2 items 1, 2, 4 | correct |
| Corollary 4.2 item 3 | correct after a wording fix ("between s and t", not "before t") |
| Lemma 5 (two-for-two) | correct; one hypothesis superfluous, upper bound "exactly" not argued in the proof (needs Δ ≤ 9) |
| F6 | correct |
| Rotation Lemma | correct; the "tie-break drops" step is really "G is 8-colourable" |

### CR Lemma 4(1), r_j = 2
Let (v; S) be σ-minimum with d_{S_j}(v) = r_j and A the component of v in G[S_j + v]. If some w ∈ A has degree ≠ r_j
in A, take a shortest v–w path; every earlier vertex has degree exactly r_j. Shift the special vertex along the path
(uncolour the next vertex, give its colour to the current one; legal because all r_j colours appear exactly once on the
current vertex's neighbourhood, else G is k-colourable). At w: degree < r_j colours G; degree > r_j lowers σ. So A is
r_j-regular, hence K_{r_j+1} or an odd cycle (Brooks), and it is an induced full component. Nothing uses r_j ≥ 3 or Δ.

### Lemma 1
* Admissible: S_j − u + v is r_j-colourable by the same shift. σ: only A − v → A − u changes, same edge count.
  c and types: A is a full component, so the other components of S_j are untouched; A − v ≅ A − u (K_r or path).
* Hidden: true only with the special vertex removed. In CR's form (arrival counted inside P_i) the target part gains
  a K3 → K4, so "never changes" is false there. The README does state the v-free setting.
* Consequence: correct. "Two parts have exactly r_i" uses d(v) ≤ 9; without it a σ-minimum partition can have a special
  vertex with no home (71,743 such partitions in the tests, all in graphs with Δ > k + 1).

### Lemma 2
* New partition (z; P_a − y, P_b − x − y, P3 − z + x + y). Admissible: 3-parts are subgraphs; x is pendant on z′; y is
  isolated/pendant when q ≤ 1. One special vertex (z). σ′ − σ = −d_{P_a−x}(y) − 1 + 1 + q. Correct.
* d_{P3}(z) = 1 needs Lemma 4(1) on the partition re-homed at x into P3. Fine.
* Not needed: that x sits in a K4, that its home is a 3-part, that y is in a 3-part. The lemma holds for any special
  vertex with exactly two neighbours in a 2-part and any y outside that part.
* The closing remark's "or K4" is empty: the only K4 is the active one and all its vertices are adjacent to x.

### Lemma 3
* Admissible: y ≁ x, its two P3 − z neighbours are in different components, x is pendant, so no cycle.
  σ′ − σ = −2 − 1 + 1 + 2 = 0. c: y's old component stays connected and non-empty (its two neighbours are adjacent);
  Z − z is non-empty and connected (z has degree 1 in P3); x pendant; y merges two components. c′ = c − 1. Correct.
* Uses y ≁ x essentially (otherwise σ′ = σ + 1). The new partition has special vertex z, so "minimum" must mean
  minimum over all special vertices. It does.

### Slot Lemma
Checked each step.
* y stays in P_a (moves once). Its component there is a K3, or the active K4: an arrival has exactly 3 neighbours in
  the part and they form a whole K3 component (Lemma 4(1) on the new partition), departures only leave the active K4.
* Z is unchanged until x enters: no arrival (x is first), no departure (a vertex leaves P3 only from the active cycle,
  and Z is active only after an entry).
* W = current P3-neighbours of y outside Z; all entered after s because N_{P3}(y) = {z, z′} at time s; none can leave
  (moves once). W = ∅: Lemma 2 with q = 1 against d_own(y) = 2. |W| = 1: z′ and w lie in different components of
  P3 − z because Z is a full component; Lemma 3.
* Uses "moves once" three times (y stays, W-vertices stay, Z frozen) and the (σ, c)-minimum start via Lemma 1.

### Lemma 4
Admissible (x gets ≤ 1 neighbour, or 2 in different components). σ: −2 + d_{P3−v}(x). c: −1 in the tie. Correct.
The tie clause fails for σ-minimum partitions that are not c-minimum, so the c hypothesis is doing real work:
C5 ∨ K3 (C5 = 0..4, K3 = 5,6,7), r = (3,2), v = 5, S_1 = {2,4,6,7}, S_2 = {0,1,3}: σ = 6 = σ_min, c = 3 > c_min = 2;
x = 2 has own-neighbours 6,7 (adjacent) and exactly two neighbours 1, 3 in S_2, in different components.

### Corollary 4.1
Re-home at v ∈ N(x) ∩ D (Lemma 1 keeps (σ, c)); 3-parts are unchanged; D − v is a full component of P3 − v.
j − 1 + e ≥ 2; (2,1) puts the two remaining neighbours in different components; (1,2) forces a common component.
Correct. Holds for triangles too. Only "exactly two own-neighbours, adjacent" is used, not "K3 component".

### Corollary 4.2
1. Correct. Backward induction from t − 1 (x's component is a K3 there because the arrival that makes it a K4 has
   exactly three neighbours in the part) to s (D is active, so x's component is not).
2. Correct: N(x) ∩ Z is what it is at time t, namely {z, z′}. Type A: Cor. 4.1 with j = 2.
3. First half correct. Second half as written ("no neighbour of x enters P3 before t") is false if read literally:
   z or z′ may itself have entered P3 before s (e.g. D was activated at s by the arrival z). Correct statement:
   no neighbour of x enters P3 **between s and t**; more strongly, no neighbour of x other than z, z′ has ever entered P3.
4. Correct (Slot Lemma).
The heading "Then, at time s:" does not fit items 3–4, which are about the interval (s, t).

### Lemma 5
* New partition (z; P_a, P_b − x + z′, P3 − y − z − z′ + x + y). Admissible: z′ has ≤ 2 neighbours in P_b − x; {x, y}
  is a K2 component (neither has another neighbour in P3 − y − z − z′). σ: P3: −1 − 1 + 1; P_b: −2 + d_{P_b−x}(z′).
  Total −1 when d_{P_b}(z′) = 3 (also < 0 for fewer). Correct, so d_{P_b}(z′) ≥ 4.
* "Exactly four" is not in the proof. It needs d(z′) ≤ 9, d_{P3}(z′) = 2, d_{P_a}(z′) ≥ 3. With Δ = 9 it holds.
* The hypothesis "y leaves for P_a ≠ P_b" is never used: the partition (y; P_a, P_b, P3 − y) does not depend on where
  y goes. The lemma is static: *if D is an active odd cycle with |D| ≥ 5, y ∈ D with cycle-neighbours z, z′, and x in
  a K3 component of a 3-part P_b has N_{P3}(x) = {z, y, z′}, then z and z′ have profile (4 in P_b, 3, 2).*
  No dynamics, no refill, no "moves once".
* Uses d_{P_b}(x) = 2 (Cor. 4.2 item 1) and z ≁ z′ (|D| ≥ 5).

### F6
One-line proof is right. No Δ, no home needed.

### Rotation Lemma
* C − y + x is a path in both cases (y interior, y an end; L = 2 included). d_{P3}(y) − d_{P3−y}(x) = 0. Edge xy, when
  y is an end, is counted neither before nor after.
* (1): σ′ − σ = d_{P2}(y) − 2. In the tie v has 2 < r_1 neighbours at home, so G is 8-colourable; calling this
  "the tie-break value drops" (to −1) is the same contradiction. No tie-break is actually needed for (1).
* (2): σ′ − σ = d − 2; tie with v ≁ y colours v; tie with v ~ y gives a CR-minimum P′ and Lemma 4(1) gives y ~ a1, a2.
* Remark on the note below the lemma ("the one exception is narrow"): on the graphs tested the tie case
  d_{P1−v−x}(y) = 2, y ~ v, a1, a2 is the common case (776,336 of 847,586 instances; 29,376 of 50,112 in
  C5[4,3,4,3,3], χ = 9, Δ = 10). These are small dense graphs, so this says nothing about Δ = 9, but "narrow" is not
  a consequence of the lemma.

## Part 2: computation

### Method
* `enum.cpp`: for a graph and r, tabulates χ of every vertex subset, then enumerates **all** admissible partitions for
  **every** v (every assignment of V − v to parts with χ(G[S_i]) ≤ r_i, no size pruning), takes the global σ-minimum
  set MIN; `check.py` computes c and CMIN = (σ, c)-minimum. χ and vertex-criticality are verified in code;
  non-critical graphs are skipped (C5[K2], C7[K2] and five others were skipped for this reason).
* `crosscheck.py`: pure-Python brute force agrees with `enum` (count, σ_min, identical MIN sets) on 6 instances.
  `enum` also reproduces the repo's 324 minimum (3,2,2)-partitions of C5[K3] per vertex (4,860 = 15 × 324).
* Graphs: 39 named (all suggested ones, K6, K9, C5 blow-ups with χ = Δ: C5[2,2,2,2,1], C5[2,2,2,2,3],
  C5[3,2,3,2,3], C5[K3]; C5[4,3,4,3,3] with χ = 9, Δ = 10, n = 17; joins), 310 random G(n,p) reduced to
  vertex-critical, 300 "structured" (joins of small pieces with cross edges deleted, reduced to vertex-critical).
  r: every vector containing a 2. Of the 1,754 instances, 1,279 have a 2-part and a part ≥ 3, 565 have two or more
  2-parts, 171 have a 2-part and two parts ≥ 3 (the (3,3,2) shape).
* Totals: 649 graphs, 1,754 (graph, r) instances, 58.3M admissible partitions, |MIN| = 349,237, |CMIN| = 319,371.

### Generalised statements (d_i(u) = neighbours of u in S_i; v special; "home" = part j with d_j(v) = r_j)
* **L4(1)** [MIN]: for each home j, the component A of v in G[S_j + v] is r_j-regular.
* **L1** [MIN]: for each home j and u ∈ A − v, (u; S_j − u + v, rest) ∈ MIN, the components differ only by
  A − v → A − u, these are isomorphic, c is equal.
* **F6** [MIN]: y in S_a, b ≠ a: d_b(y) ≥ r_b or d_b(y) ≥ d_a(y). Counted: instances with d_b(y) < r_b.
* **L2** [MIN]: t with r_t = 2, d_t(v) = 2, z a neighbour of v in S_t, y in S_a, a ≠ t, q = d_{S_t − z}(y) + [v ~ y]:
  q ≤ 1 ⇒ d_a(y) ≤ q. *Strict*: v has a home b ≠ t with r_b ≥ 3, and r_a ≥ 3.
* **L3** [CMIN]: t, z as in L2; y in S_a, a ≠ t, y ≁ v, d_a(y) = 2 with adjacent own-neighbours ⇒ y does not have
  exactly two neighbours in S_t − z in different components. *Sharp* = exactly two neighbours there.
* **L4** [CMIN]: x in S_b, d_b(x) = 2, own-neighbours adjacent, t ≠ b with r_t = 2 ⇒ d_t(x) ≥ 2, and if = 2 they
  share a component of G[S_t]. *Sharp* = d_t(x) = 2.
* **C4.1** [CMIN]: t with r_t = 2, d_t(v) = 2, D = component of v in G[S_t + v]; x in a K3 component of another part,
  j ≥ 1 neighbours on D, e in S_t − D ⇒ j + e ≥ 3, (j,e) ≠ (2,1), and (1,2) ⇒ common component.
* **L5 static** [MIN]: t with r_t = 2, N_{S_t}(v) = {z, z′}, z ≁ z′; x in S_b, b ≠ t, x ~ v, N_{S_t}(x) = {z, z′} ⇒
  d_{S_b − x}(w) ≥ min(r_b, d_b(x) + 1) for w = z, z′. *Strict*: x in a K3 component, r_b ≥ 3 (then d_b(w) ≥ 4).
* **ROT** [MIN]: home j with A complete, x ∈ A − v, t ≠ j with r_t = 2, N_{S_t}(x) = ends of a path component C;
  y ∈ C: (1) d_i(y) ≥ min(r_i, r_j) for i ∉ {j, t}; (2) d_{S_j − x}(y) ≥ r_j, or = r_j − 1 with y ~ v
  (and y joined to A − v − x when r_j ≥ 3). *Strict*: r_j ≥ 3 (and r_i ≥ 3).

### Results (all runs; per-instance lines in `*.out`, raw rows in `rows_*.json`)

| Statement | Partitions examined | Hypothesis held | Violations | Remark |
| --- | --- | --- | --- | --- |
| L4(1) | 349,237 MIN | 454,819 active components | 0 | 17,074 long odd cycles, 107,661 triangles, 112,744 K4 |
| L1 | 349,237 MIN | 1,614,828 moves | 0 | |
| F6 | 349,237 MIN | 296,521 | 0 | |
| L2, relaxed | 349,237 MIN | 31,920 | 0 | y in a 1- or 2-part in all of them |
| L2, strict shape | 349,237 MIN | **0** | 0 | **vacuous as an implication**; see below |
| L3 | 319,371 CMIN | 123,754 (strict 101,838); sharp 82,196 | 0 | sharp cases in 25 instances: 6 named (four C5 blow-ups incl. C5[4,3,4,3,3], two joins of C5[2,2,2,2,3]), 19 structured |
| L4 | 319,371 CMIN | 725,565; sharp 291,886 | 0 | |
| C4.1 | 319,371 CMIN | 193,998 | 0 | (j,e) seen: (1,2) 31,902; (2,2); (3,0); (3,1); (3,2); (4,0); (5,0); (5,1); (7,0) |
| L5 static | 349,237 MIN | 57; strict **4** | 0 | strict test is thin (one graph) |
| ROT (1) | 349,237 MIN | 1,098,432; strict 476,292 | 0 | equality in 380,656 |
| ROT (2) | 349,237 MIN | 847,586; strict 586,234 | 0 | tie case in 776,336 |

Lemma 2, strict shape: the antecedent q ≤ 1 with v in an active K_{r+1} of a part with r ≥ 3 and y in a part with
r ≥ 3 never occurs. The strict domain has 592,994 triples (v, z, y); all have q ≥ 2 (288,006 have q = 2, so the bound
is tight), and 592,986 of them have d_own(y) ≥ 2, where the lemma forces q ≥ 2. So the lemma is confirmed there in
contrapositive form, but no instance with q ≤ 1 and d_own(y) ≤ q exists in the sample.

No violating instance exists, so none is printed.

### Proof-step check (`swapcheck.py`, no minimality)
On random admissible (3,3,2)-partitions of random graphs, every tuple satisfying a proof's local premises was taken,
the proof's new partition built, and admissibility, σ′ − σ and c′ − c compared with the written claim.
Instances / mismatches: L2 370,177 / 0; L3 3,290 / 0 (admissible, tie, c − 1); L4 54,975 / 0 (drop) and 17,139 / 0
(tie, c − 1); L5 7,607 / 0 (admissible, K2 component, σ formula); ROT(1) 383 / 0; ROT(2) 413 / 0.

### Dynamics (`dynamics.py`)
Random maximal move sequences, each vertex moving once, from (σ, c)-minimum starts: 97,500 walks, 149,380 moves on 15
named and 414 structured instances (two more named instances have no start with a home). Every state reached is in CMIN (Lemma 1 Consequence): 0 failures. Slots opened:
44,978 (19,783 on cycles of length ≥ 5). Refills: 12,888, **all with x ~ y and all on triangles**; 0 Slot Lemma
violations. **Vacuous:** the Slot Lemma's branch x ≁ y (needs |W| ≥ 2) never occurred, and no long-cycle slot was ever
refilled, so Corollary 4.2 items 1–3 and Lemma 5's dynamic setting were never exercised.

### Controls
* σ_min + 1 partitions treated as minimum (53,642 partitions, 9 graphs): violations appear for L4(1) 52,200,
  F6 2,136, L2 2,784, L3 30, L4 752, L5 static 5,584. None for C4.1 and ROT, so for those two this control shows no
  teeth; their evidence is the reading, the proof-step check and the tightness counts.
* σ-minimum partitions with c > c_min treated as (σ, c)-minimum (1,319 partitions): L4's tie clause fails 2,121
  times. No such partition met the premises of L3 or C4.1.

### Limits
* Δ = 9 cannot be tested: a vertex-critical graph with χ = Δ = 9 other than K9 is a Borodin–Kostochka
  counterexample. The Δ-dependent steps (two homes; "exactly four" in Lemma 5; profiles) rest on the reading only.
  The closest real settings used are χ = Δ = 5, 6, 7, 8 (C5 blow-ups) and χ = 9, Δ = 10.
* Graphs have ≤ 17 vertices; long-cycle refills and x ≁ y refills do not arise at this size.

## Files (all under `/home/claude/bkdb/research/swap/agents/referee/`)
`enum.cpp` (enumerator), `check.py` (statement tests), `run.py` (graph families, controls), `crosscheck.py`,
`swapcheck.py`, `dynamics.py`, `run_all.sh` (reproduces everything, about 6 minutes, one process),
outputs `*.out`, `rows_*.json`.
