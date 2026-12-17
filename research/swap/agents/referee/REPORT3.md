# Referee report, round 3: Blocker, Mate-twin, Structure Lemma, Theorem, twinall.py (2026-12-17)

Scope: `research/swap/twinall/README.md` sections 2 and 4, and the model `twinall.py`.
No existing file edited (twinall.py is imported, not changed), nothing committed.

**Bottom line.** I could not break any of the four proofs. All are correct as mathematics; three statements need
wording repairs, listed below. The model's constraints are sound as far as a full read shows; its two INFEASIBLE
claims for L = 5 are confirmed by an independent brute force that uses only the hand facts. One encoding mismatch
(`no23`) was found and closed by an extra run. Nothing dynamic could be tested: no small graph has the hypotheses of
the Mate-twin Lemma in the (3,3,2) shape.

## Part 1: reading

| Statement | Verdict |
| --- | --- |
| Blocker Lemma | correct; "S3F moves m there" should read "S3F forces a move into the other 3-part" |
| "6(a)" as stated in the standing assumptions | correct in both uses |
| Mate-twin Lemma | correct; hypothesis (c) is stronger than needed |
| Structure Lemma | correct; more is true (the club structure is unique) |
| Theorem | correct; the choice of witnesses needs two stages (below) |
| Rule R2′ | well defined on a cycle whose non-entrant vertices are unmoved; not beyond that |

### 1. Blocker Lemma
* Re-homing: m is in the active K4, so (m; …) is admissible with the same sizes, σ, c; it is Π-minimum. With m
  uncoloured, d_{P3}(m) ≤ 1 would colour G, and d_{P3}(m) = 2 makes P3 a home, so Lemma 4(1) (round 2, valid for Π)
  gives an odd cycle through m: the two neighbours are the two ends of **one** path component. So "one neighbour in
  Z and one elsewhere" cannot happen; a neighbour in Z forces N_{P3}(m) = {z, z′}.
* Otherwise d_{P3}(m) ≥ 3; own part 3 (the K4); other 3-part ≥ 3. Sum ≥ 9, so equality: exactly 3 there.
* Degree 8: then 3 + 3 + 3 > 8, so a degree-8 member cannot be a blocker at all. The lemma covers it (the "exactly
  three" branch is empty), it is not a gap.
* Wording: S3F then sends *some* unmoved member with exactly three neighbours across, not necessarily m. The
  conclusion used ("x does not enter Z while m is an unmoved member of its K4") is unaffected.
* |D| ≥ 5 is not used.

### 2. Mate-twin Lemma
(a) **"6(a)".** Let u be a vertex of the active component and S a K3 full component of another 3-part P_i with two
neighbours of u. d_{P_i}(u) ≥ 3 (else colour u) and ≤ 4 (Lemma 4′(5): 5 there leaves ≤ r − 1 in the third part).
d = 3: P_i is a home, the three neighbours are one K3 full component (Lemma 4(1)), hence S. d = 4 and u ≁ s3:
the two neighbours a, b outside S lie in other components; permute colours there so that a, b avoid the colour of
s3 (possible whether a, b are in one component or two, adjacent or not); u takes that colour: 8-colouring.
Both uses qualify: y is on the active cycle at time s; v2 is in the active K4 C just before τ1. So d ≤ 4 holds in
both situations.

(b) **Step 1, "it contains y".** After y's move y is the uncoloured vertex; the next move takes another vertex of
its K4, and from then on y is a coloured vertex of P_a. At τ1 the uncoloured vertex is v1 ≠ y (v1 enters P_b, y went
to P_a), so y ∈ S_a at τ1 even when τ1 immediately follows s. w ~ y by (a). Correct.

(c) **Step 2.** w is unmoved at τ1 (unmoved at s, club not activated in between) and has exactly three neighbours
in P_a, so S3F as worded forbids entering P3 at τ1. If x itself left to P_a it would never enter Z, which is the
conclusion; under the supposition the mover is w or m. The club is then the K3 {v1, x, q}; a component of a 3-part
changes only by an arrival into it or a departure from the active K4, so it is unchanged until τ2, and τ2 ≤ t exists
because x leaves at t from an activation of this club. N_{P_b}(v2) = {v1, x, q}. Correct.

(d) **Step 3.** v1, v2 ∈ N(x). Not w, m (members; the departed one has moved). Not z, z′ (in Z until t ≥ τ2). Not y
(moved). At time s the neighbours of x are w, m (own part: X is a full K3), z, y, z′ (P3, pure) and the rest in P_a.
So v1, v2 ∈ P_a at s. Each moves only when it arrives in the club, so each was unmoved at s and stays in P_a until
then; in particular v2 ∈ P_a just before τ1 and v2 is not the uncoloured vertex g (g has moved). C is a full
component of P_a + g and v2 ~ v1 ∈ C, so v2 ∈ C. X is intact just before τ1. 6(a) for v2: joined to X. Correct.

(e) **Step 4.** At τ1, C − v1 is a K3 full component of P_a containing v2; v2 ~ w and N_{P_a}(w) is a K3 full
component containing y; so the two components coincide and y ∈ C. Correct.

(f) **Step 5, the 15 edges.** X: xw, xm, wm (K3 component). y–X: yx (twin), yw (hypothesis (a)), ym (6(a) at s).
v1–X: three (arrival at τ1, N_{P_b}(v1) = X). v2–X: v2x, v2q (arrival at τ2) and the third by 6(a) before τ1.
yv1, yv2 (y ∈ C, Step 4). v1v2 (arrival at τ2). 3 + 3 + 3 + 3 + 3 = 15. K6.

What the proof needs:
* Only "no vertex entered Z before t" (Step 1). It does **not** need "no refill anywhere before t".
* "Each vertex moves once": y stays in P_a; v1, v2 are in P_a from s until they arrive; the departed mate does not
  return; w is unmoved at τ1 for S3F; v2 ≠ g.
* Δ = 9 (degree count in Step 1 and d ≤ 4 in 6(a)), ω ≤ 5, S3F at τ1, Lemma 4(1) under Π.
* Hypothesis (c) is used only to make y go to P_a. The lemma holds with (c) replaced by "y leaves to the 3-part not
  containing x" (covers profile (3,3,2) as well). It fails only for the ping-pong y → P_b.
* A degree-8 w makes Step 1 contradictory at once (no room for d_{P3}(w) ≥ 3); covered.

### 3. Structure Lemma
* **Lemma S step.** For the twin x_{i+1} (1 ≤ i + 1 ≤ L − 1): v = c_i, q = c_{i+2}, x has exactly one neighbour
  (c_{i+1}) in P3 − v − q; if q has ≤ 2 neighbours in part(x) − x the exchange is admissible and
  σ′ − σ = 1 − 2 + (d(q) − 1) − 2 = d(q) − 4 < 0. d_{P3−v}(q) = 2 uses c_{i+3} ≠ c_i, i.e. L ≥ 5. So
  d(c_{i+2}) ≥ 4 and, by the mirror, d(c_i) ≥ 4. Valid at i = 0 and i = L − 2 (indices mod L; c_0 can be the
  uncoloured vertex like any other vertex of D).
* **One part.** Each cycle vertex has four neighbours in at most one 3-part (2 + 4 + 4 > 9). Writing p_i for the
  part of x_i: c_k forces p_{k−1} = p_{k+1} for 2 ≤ k ≤ L − 2, so odd-indexed twins agree and even-indexed twins
  agree; c_0 forces p_{L−1} = p_1 and L − 1 is even, 1 is odd. All equal. Every c_k is c_{i±1} for some twin, so
  every c_k has exactly four neighbours in P_b, three in P_a, degree 9. Degree 8 is thereby excluded, not ignored.
* **"Two of three consecutive twins are mates."** Form of 5(a) used: *if c is uncoloured and has exactly four
  neighbours in P_b, some component of P_b contains at least three of them* (otherwise in every component the
  neighbours of c miss a colour; permute so they all miss colour 3; c takes it). At an interior c_i the four
  neighbours are three twins and one more vertex; if the twins lay in three different clubs no component could
  contain three neighbours. Correct. (README's "two neighbours in different K3 components ⇒ joined to one of them"
  is the same fact for d = 4.)
* **L = 5.** All four cases checked: (x1x2)&(x3x4): c0 would be joined to the club of x1 or of x4, so c0 ~ x2 or x3;
  (x1x2)&(x2x4): c1 ~ x4; (x1x3)&(x3x4): c3 ~ x1; (x1x3)&(x2x4): c1 ~ x3 or x4. Each contradicts the twins' fixed
  cycle neighbourhoods. The clubs in cases 1 and 4 are distinct because a club has three vertices.
* **L ≥ 7.** c3, c4, c5 are interior for L ≥ 7 and x6 exists. The chain is right; for L = 7, N_D(x6) =
  {c5, c6, c0} does not contain c3, as needed.
* **More is true** (`structure_bf.py`, hand facts only, every set partition of the twins into clubs, L = 5, 7, 9,
  11): exactly one club structure is feasible, {x1}, {x2,x3}, {x4,x5}, …, {x_{L−1}}. So the mate pairs are exactly
  (x_{2k}, x_{2k+1}); the branch "(x2,x4) mates" of the L ≥ 7 chain is in fact empty.

### 4. Theorem
* "Guarded" is well defined: the part with four neighbours of c_i is unique when it exists.
* A guarded slot satisfies (a), (b), (c) of the Mate-twin Lemma for each unmoved pure twin. Moved pure twins cannot
  move again. So guarded slots and twin-free slots are fine.
* The contradiction needs two stages, which the text compresses into "witnessing": (1) pick any unmoved pure twins;
  the Structure Lemma gives a common P_b with d_{P_b}(c_i) = 4 for every i, and (applied with any one twin swapped)
  every pure twin lies in P_b; (2) now "slot i is not guarded" means some unmoved pure twin x_i has no unmoved
  blocker mate adjacent to c_i; choose those; the Structure Lemma gives mates x_j, x_{j+1}; x_j is unmoved, adjacent
  to c_{j+1}, and N_{D − c_{j+1}}(x_j) = {c_{j−1}, c_j} ≠ {c_j, c_{j+2}} since L ≥ 5. Contradiction. Correct.
* The theorem covers a cycle at its first activation only (all non-entrant vertices unmoved), and pure twins only.
  The section title ("never") holds under R2′ + S3F, not unconditionally.
* The stored witness is consistent with the theorem: slots c2, c3, c4 are guarded, c1 is not.

### 5. twinall.py
Read in full. Every constraint is a necessary condition, or a relabelling without loss of generality:

| Item | Finding |
| --- | --- |
| prefix use, key ordering | sound: all constraints are symmetric in the free slots; part swap fixed by B[x1] = 0 |
| support constraint | sound: only cycle neighbours and twin mates need names |
| `named` (full = 0) | needs room for ≤ 23 further cycle neighbours (35 incidences minus 12 used by twins) and ≤ 8 mates: 31 free slots. **M = 40 already suffices**; M = 48 is not needed |
| degrees, cyc, L4, L6a, club | sound; `club` is only implied, never forced without a reason |
| 5a | sound; conclusion is weaker than the fact (one named mate adjacent, or a mate unnamed) |
| F6 | only between the two 3-parts: the direction that survives size-first |
| C1 table `good_patterns` | sound: with ≤ 1 P3-neighbour off D the odd pair must lie on D − v, for every v ∈ D; positions and parity are computed correctly |
| Lemma S | matches the lemma: a = d_{P3−v−q}(x), b = d_{P_p−x}(q), d_{P3−v}(q) = 2 − [q ~ v] |
| T2 | sound, weaker than the lemma; not needed for the infeasible runs |
| `nb` | matches the definition of blocker; quantifies over **named** mates, so it is sound only together with `named` (all reported runs have it) |
| `no23` | **mismatch:** encodes "x2 not adjacent to x3", not "not club-mates". Twins in different parts could be adjacent without being mates, so the run alone does not give "x2, x3 are mates" |

The `no23` loophole is closed: `twinall_check.py B` (OPTS=pure,named plus "x2, x3 in different parts", M = 40) is
INFEASIBLE in 47 s. `twinall_check.py A` reproduces `pure,named,no23` INFEASIBLE at M = 40 in 106 s.
I did not re-run a satisfiable instance (memory limit here); satisfiability of the base model rests on the stored
log and witness.

**Independent check.** `structure_bf.py` and `structure_nb.py` use only: all twins in P_b, exactly four
P_b-neighbours per cycle vertex, 6(a), 5(a). For L = 5 they enumerate all 14 club structures and every adjacency of
the club extras to the cycle: 1 feasible structure, 2 completions (mirror images, the README's "unique up to
reflection"); x2, x3 are mates in both; in both, some twin has two blocker mates. Both computed claims (`no23`,
`nb` infeasible) agree with twinall.py.

## Part 2: small graphs
576 instances with a 2-part and a part ≥ 3 (named, structured seed 1, random seed 1); 9,298 (y, partition) pairs
with an active cycle of length ≥ 5 among Π-minimum partitions.
* Pure twins: 4, all in one graph (st1_104, n = 13, χ = 7, Δ = 10, ω = 6) with r = (3,2,1). All four have a mate
  adjacent to y that is a blocker, and y has 5 or 6 neighbours in x's part.
* That vector has only one 3-part, so there is no "other 3-part P_a", and Δ ≠ k + 1. The Mate-twin Lemma is not
  testable there. In the (3,3,2) shape: 0 instances. **Vacuous**, as expected.

## Untested
Mate-twin Lemma and Theorem: no instance, reading only. Structure Lemma: checked combinatorially for L ≤ 11, not on a
graph. Impure twins, non-first refills, cycles re-activated with moved vertices: outside all four statements.

## Files (`/home/claude/bkdb/research/swap/agents/referee/`)
`structure_bf.py`, `structure_nb.py`, `twinall_check.py`, `part2_r3.py`, `part2_r3_detail.py`, `run_all3.sh`,
outputs `structure_bf.out`, `structure_nb.out`, `twinall_check.out`, `part2_r3.out`, `part2_r3_detail.out`.
