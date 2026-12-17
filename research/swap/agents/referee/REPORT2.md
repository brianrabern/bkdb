# Referee report, round 2: size-first potential and twin lemmas (2026-12-16)

Scope: (A) `research/swap/SIZE_FIRST.md` (Π-minimum, C1–C5; source `agents/strategy/REPORT.md`),
(B) `research/swap/agents/twins/REPORT.md` (Lemma S, T1–T4). Independent reading and independent code.
No existing file edited (round-1 scripts are imported, not changed), nothing committed.

**Bottom line.** One gap found: **T4(c)** does not follow from T4(a),(b) (a case is omitted, below). Everything else
checks. Putting |S3| first is legitimate. Two glosses overclaim (T3 "no static argument", C5 "Lemma 9 is CR's own").
0 violations in 133,883 Π-minimum partitions and 216,085 simulated refills. Long-cycle refills never occur in the
simulations, so C2/C4 are confirmed only on triangles (K2 clubs).

## Part 1: reading

| Statement | Verdict |
| --- | --- |
| Π-minimum is move-invariant; size-first is legitimate | correct |
| "What survives / what is lost" list | correct as far as it can be checked here; see 1.1 |
| C1 | correct |
| C2 | correct |
| C3 | correct |
| C4 | correct; uses "moves once" (1.3) |
| C5 | first two sentences correct; "Lemma 9 for 3-part clubs is CR's own" not established here |
| Lemma S | correct (q ∈ D is not needed) |
| T1 | correct; "= 4" needs Δ ≤ 9, the proof shows ≥ 4 |
| T2 | correct, including the tie step |
| T3 | correct; the conclusion drawn from it is an overclaim |
| T4(a) | correct |
| T4(b) | correct under its supposition read literally |
| T4(c) | **gap**: omitted case |

### 1.1 Is it legitimate to maximise |S3| first?
Yes. Write partitions (v; S1, S2, S3). A move replaces v by u ∈ A in the same part, so every |S_i|, σ and c are
unchanged; Π-minimum is move-invariant.

**Lemma 4(1) re-proved for Π.** Let (v; S) have |S3| maximum and σ minimum among those, d_{S_j}(v) = r_j, A the
component of v in G[S_j + v]. Shift the special vertex along a shortest path in A to a vertex w of degree ≠ r_j
(each shift uncolours the next vertex and gives its colour to the current one; legal because all r_j colours occur
exactly once around the current vertex, else G is 8-colourable). Every intermediate partition has the same part
sizes. At w: degree < r_j colours G; degree > r_j lowers σ at equal |S3|. So A is r_j-regular. No comparison with a
smaller S3 occurs. Lemma 4(2) is 4(1) on the partition after the move (same sizes). The two homes of the special
vertex come from colouring and d ≤ 9, not from σ.

**Classification of every fact used so far.**

| Fact | Comparison made | Under Π |
| --- | --- | --- |
| CR Lemma 4(1),(2) | special vertex shifted inside one part; sizes equal | holds |
| Lemma 4′(4),(5), F3, Lemma 5(a), 5′(a), Lemma 6(a)/F5′, 6-R, 6-S, Pairing, T4(a) | 8-colouring or degree count | holds |
| Lemma 1 (round 1) | sizes equal | holds |
| Rotation (1),(2), Lemma 5 (two-for-two), Lemma S, T1, T2, T3 | one vertex into S3, one out; |S3| equal | holds |
| Lemma 2, Lemma 3, Lemma 4 (one-for-one), Cor. 4.1, Slot Lemma | S3 grows by one | holds, strengthened: the swap is an outright contradiction (Lemma 2 becomes "q ≥ 2 always"; Lemma 4 becomes C1) |
| Cor. 4.2 | uses the above | holds |
| F6, both parts ≠ P3 | |S3| equal | holds |
| F6, y moves into P3 | S3 grows | holds trivially (premise never true, by C1) |
| **F6, y ∈ P3 moves to a 3-part** | **S3 shrinks** | **lost** |

So the only fact whose proof compares with a smaller S3 is F6 in the direction P3 → 3-part, as SIZE_FIRST says.
Consequences the note does not spell out:
* A Π-minimum partition need not be σ-minimum (Part 2: σ_Π > σ_min in 186 of 811 instances). "Minimum" in every
  surviving statement now means "σ-minimum among partitions with |S3| maximum". Nothing may be imported that was
  derived for globally σ-minimum partitions with F6 in the lost direction.
* `research/static/static.py` encodes F6 for all directions. Its results cannot be combined with C1/C2/C4 unless
  that direction of F6 is switched off.

**CR Lemmas 5(b),(c), 6, 7, 8, 9 (task item 4).** arxiv.org is blocked from the shell. Through the web-fetch tool I
could read ar5iv.arxiv.org/html/1305.3526 only as model-written summaries of 100,000-character chunks (offsets 0 to
500,000), not verbatim. According to those summaries: Lemma 5 is a statement about a graph H with χ(H) = Σ χ(A_i) and
has no partition-minimality hypothesis, all three parts end in colourings; Lemma 6 uses Lemma 5(a),(b) plus a
(χ−1)-colouring; Lemma 7 uses Lemma 6(b) and a shortest counterexample; Lemma 8 uses Lemma 4 (the degree bound),
Lemma 5 and (χ−1)-colourings; Lemma 9's Claims 1–5 cite Lemma 6. No σ comparison appears outside Lemma 4. That is
consistent with the note's claim, but it is **not a line-by-line audit**; the audit item stays open.

### 1.2 C1, C2, C3
* **C1.** Moving x into S3 leaves a subgraph in x's old part, so the partition is admissible iff G[S3 + x] is
  bipartite, i.e. iff x does not have two neighbours in one component of G[S3] in different colour classes. Correct.
  Needs only "|S3| maximum". (For v itself the same conclusion is Lemma 5′(a).)
* **C2.** Partition used: at time t re-home at x; (z; S_a − y, S_b, (S3 − z) + x + y). 3-parts are subgraphs; exactly
  one uncoloured vertex (z); |S3| + 1. So the 2-part is not bipartite. x's only neighbour in S3 − z is z′, so with
  x ≁ y the odd cycle goes through y. Claim "y's other P3-neighbours W entered after s, none in Z": a vertex of P3
  adjacent to y at time s is z or z′ (D is a 2-regular full component), so every w ∈ W was outside P3 at time s and
  therefore outside D ⊇ Z; Z is unchanged because x is the first entrant and vertices leave P3 only from the active
  cycle. The component of z′ in (S3 − z) + x is Z − z + x, disjoint from W. Correct. y need not be in a K3 club.
* **C3.** An arrival has exactly two P3-neighbours and closes an odd cycle that is a full component (Lemma 4(2)), so
  both neighbours are the ends of one path component: no merge. The next move takes a vertex off that cycle: a
  path, no split. Non-path components are never entered. If w1 (entered first) and w2 are in one component at time
  t, then w2 entered w1's component, which was active when w1 arrived. That entry is a refill in the defined sense:
  the component's last activation was followed by an exit y′, and w2 enters at the ends of D′ − y′, which are the
  cycle-neighbours of y′; it is the first entry after y′ left. An entry into the initial active cycle's leftover is
  also a refill. Correct.

### 1.3 C4, C5
* "First refill" is well defined: refills are moves, totally ordered in time. C4 follows from C2 + C3.
* "Each vertex moves once" is used in three places: (i) y is still outside P3 at time t (the hybrid recolours y into
  P3); (ii) w1 is still in P3 at time t, so its component can be traced back (C3); (iii) Cor. 4.2 for the type B
  description. "W entered after s" and "Z unchanged" do not need it.
* C4's appeal to Cor. 4.2 is fine for triangles too (|D| ≥ 5 is not used in items 1–2).
* **C5.** If no refill has x ~ y then by C4 there is no refill at all, so no P3 component is activated twice
  (and the initial active cycle is never re-entered). A never-active P3 component has only unmoved vertices, so no
  P3 club is exhausted. Correct. The further step "no 3-part club sends twice into the same P3 club, so Lemma 9 for
  3-part clubs is Cranston–Rabern's own" assumes that the only way CR's proof of Lemma 9 meets a P3 club is as the
  twice-entered partner Y. From the summaries, the proof starts by extracting a repeated pair (X, Y) by a counting
  argument on sp(S) ≤ 2; whether that extraction can produce two sends into P3 that hit different P3 clubs was not
  checkable. Status: plausible, depends on the audit.

### 1.4 Twins report
* **Lemma S.** (v; P_p − x + q, ·, P3 − v − q + x): x pendant or isolated, q has ≤ 2 neighbours. σ expression
  correct, edge xq stays a cross edge. Sizes equal, so valid for σ and for Π. q ∈ D and "D − v is a path" are unused.
* **T1.** v = z, q = z′: 1 − 2 + 2 − 2 = −1 for d_{P_b}(z′) = 3 (and < 0 for less). Uses z ≁ z′. Gives ≥ 4;
  equality needs d ≤ 9, d_{P3} = 2, d_{P_a} ≥ 3. Same statement as my round-1 "static Lemma 5".
* **T2.** Checked the three points asked.
  1. *Admissibility.* z′ has three neighbours m, m′, w in P_b − x, so Lemma S does not apply; the direct argument is
     right: {m, m′} is a K2 component of P_b − x (T_x was full), w is in another component, permute colours there so
     that w avoids the third colour. P3 − z − z′ + x: x is pendant on y.
  2. *Tie ⇒ minimum.* σ′ − σ = 1 − 2 + 3 − 2 = 0, sizes equal, so P′ is σ-minimum (and Π-level minimum). Lemma 4(1)
     needs only that, not c.
  3. *Homing of z.* In P′: P3′-neighbours y, z₂, x; P_b′-neighbours = the three old ones other than x (z ≁ z′);
     P_a: three. z has exactly r = 3 in P_b′, so it can be homed there and its three neighbours form a K3 **full**
     component of P_b′. If one of them were a mate m, the component would contain z′ (m ~ z′), which is not a
     neighbour of z. So z sees no mate, the K3 avoids T_x, is not adjacent to z′ or to x, hence is a full component
     of P_b. Correct.
* **T3.** Exchange is admissible, a tie, and keeps all component types; it equals the two moves y → P_b, x → P3.
  Correct. But "no static argument can exclude it" (SIZE_FIRST) does not follow: T3 shows that no quantity invariant
  under this exchange separates the two partitions. It does not show the configuration exists, and it says nothing
  about arguments that are not potentials (ω ≤ 5, d1-reducible subgraphs, degree counts on the named vertices).
* **T4(a).** x → P3 − z′ (pendant on z), z′ → the part where it has ≤ 2 neighbours: a full 8-colouring. Correct;
  it is Rotation (1),(2) for the path ends with a shorter proof.
* **T4(b).** With M = the three old mates of x_e (origin O), F = its four neighbours in O′, p, p′ its two
  cycle-neighbours at entry: x_l ∈ M is forced, and (a) at x_l's entry needs a third O-neighbour besides M − x_l.
  Under the supposition read literally (no off-cycle neighbour of x_e changes part, *including by entering P3*), no
  slot next to x_e other than q_l's can have been refilled, so the third neighbour is q_l. Correct.
* **T4(c): gap.** (c) weakens the supposition to "no neighbour of x_e moves from the other 3-part into x_e's origin
  part". That does not exclude the following, which satisfies T1, T4(a) and d(x_e) = 9 at every step:
  1. x_e enters from O with profile (3 in O, 4 in O′, 2 in P3); cycle-neighbours p, p′ (originals).
  2. p′ exits **into O**; its slot is refilled by a pure twin x_1 ∈ F (from O′). T1 at that exit needs
     d_{O′}(x_e) = 4, d_O(x_e) = 3: true.
  3. p exits (anywhere); its slot is refilled by a pure twin x_l ∈ M (from O). T1 needs d_O(x_e) = 4 and
     d_{O′}(x_e) = 3 while p is on the cycle: true, the four are M ∪ {p′}, and F − x_1 has three.
  Result: adjacent arrivals x_e, x_l with the same origin, no vertex ever moved between the 3-parts. The correct
  conclusion is: *for a same-origin adjacent pair, a neighbour of x_e enters x_e's origin part before the later
  exit; it comes from the other 3-part, or it is x_e's other original cycle-neighbour leaving P3.* The same omission
  affects the last sentence of (c) ("must be old club-mates with the replaced vertex parked in their part").
  This is a hole in the argument, not a counterexample graph.

## Part 2: computation

### Method
`enum2.cpp` enumerates all admissible partitions for every v (as round 1) and returns PiS = those with |S_t| maximum
and then σ minimum, for the 2-part t; `check2.py` adds c (PiC). With several 2-parts only the first index is used as
t: parts with equal r are interchangeable by relabelling, so the other choices give mirror images.
Graphs: the 39 named graphs of round 1, 150 structured, 120 random; 309 graphs, 811 (graph, r, t) instances.

### Is Π-minimum a subset of σ-minimum?
| | instances |
| --- | --- |
| σ_Π > σ_min (maximising |S_t| costs σ; PiS and MIN disjoint) | **186** |
| σ_Π = σ_min, PiS = MIN | 469 |
| σ_Π = σ_min, PiS a proper subset of MIN | 156 |

Partitions: |MIN| = 175,733, |PiS| = 133,883, |PiS ∩ MIN| = 100,874.
* χ = Δ blow-ups (the closest analogues of the Δ = 9 setting): C5[2,2,2,2,1], C5[2,2,2,2,3], C5[3,2,3,2,3], C5[K3]
  and also C5[4,3,4,3,3] (χ = 9, Δ = 10): PiS = MIN for every r, no cost.
* But χ = Δ does not guarantee it: Chvátal graph (χ = Δ = 4), r = (2,1): σ_min = 5 with |S_t| = 7, σ_Π = 9 with
  |S_t| = 8.
* With r = (3,3,2), χ = 9: Grötzsch ∨ K5 has σ_min = 12 (|S3| ∈ {6,7}) and σ_Π = 15 (|S3| = 8).

### Static tests (hypothesis held / violations)
| Statement | on PiS (size-first) | on MIN (plain σ) |
| --- | --- | --- |
| Lemma 4(1) | 219,891 / 0 | 229,616 / 0 |
| Lemma 1, moves stay in the class with equal c | 673,184 / 0 | 734,662 / 0 |
| C1 | 1,096,584 / 0 | fails 81,692 of 1,479,551 (C1 really needs size-first) |
| Lemma 2 strengthened (q ≥ 2) | 618,036 / 0 | fails 10,036 of 796,074 |
| F6, both parts ≠ t | 21,471 / 0 | 22,317 / 0 |
| F6, into t | premise never true | 8,286 / 0 |
| F6, out of t | **fails 27,066 of 153,967** (the predicted loss is real) | 106,858 / 0 |
| T4(a) | 139,340 / 0 | 203,724 / 0 |
| Lemma S | 375,255 / 0 (373,872 ties) | 511,449 / 0 |
| T1 | 13 / 0 (strict shape 4) | 15 / 0 (strict 4) |
| T2 | **0: vacuous** | **0: vacuous** |
| Rotation (1) / (2) | 406,706 / 0, 379,122 / 0 | 389,310 / 0, 346,686 / 0 |

10,791 active long odd cycles occur in PiS, so the static tests see long cycles; T1 is thin and T2 never applies
(a pure twin with both z, z′ of own-degree 4 in its part does not occur at this size).

### Proof-step check (`swapcheck2.py`, random admissible (3,3,2)-partitions, no minimality)
Lemma S 650,613 (admissible, σ formula); C2 hybrid 36,258 (bipartite iff y has no opposite pair in one component;
3-parts stay colourable); T4(a) 39,363 (full colouring exists); T2 planted 27,601 (3-colourable, bipartite, tie,
z's neighbour counts); T3 planted 29,795 (admissible, tie, same component types, y becomes a pure twin).
0 mismatches everywhere.

### Dynamics (`dynamics2.py`, `dynamics2_focus.py`; each vertex moves once; random legal moves)
From Π-minimum starts: 427,400 sequences, 1,386,924 moves, every state again Π-minimum, C3 (no merge, no split)
never violated in 457,803 entries and 468,109 exits.

| | count |
| --- | --- |
| refills | 216,085 |
| refills with x ~ y | 216,007 |
| refills with x ≁ y | 78, all in C5[2,2,2,2,3] (χ = Δ = 6), r = (2,2,1); **C2's alternative held in all 78** |
| C2 violations | 0 |
| sequences with a first refill | 138,770 |
| first refills with x ≁ y (C4 violations) | 0 |
| first refills on a cycle of length ≥ 5 | **0** |
| refills of any kind on a cycle of length ≥ 5 | **0** |

Control, same walks from plain (σ, c)-minimum starts: 188 refills, all first refills, have x ≁ y with C2's
alternative failing (Moser ∨ K2, r = (2,2,1): 113; C5[2,2,2,2,1] ∨ K2, r = (2,2,2): 75). Example: Moser ∨ K2
(spindle 0..6 with edges 01 02 12 13 23 04 05 45 46 56 36; 7, 8 universal), parts {7,8} | {1,2,4,5} | {0,3},
special 6: y = 0 left the triangle {0,7,8} earlier, x = 3 ≁ 0 now enters at 7, 8. The hybrid {8,3,0} is a path, so
this σ-minimum partition did not have |S_t| maximum. In these controls y is parked in a 1-part or 2-part, so they do
not contradict the round-1 Slot Lemma; they show that C2/C4 need size-first.

### Vacuous or thin
* C2, C4 on long cycles: no refill of a cycle of length ≥ 5 in any sequence. Everything dynamic is on triangles.
* C2's second alternative: exercised 78 times, in one graph.
* T2: never applicable. T1: 13 instances (4 in strict shape).
* T4(b),(c), C5, rule R: not testable at this size; reading only.
* Δ = 9 itself: untestable (round 1).

## Files (under `/home/claude/bkdb/research/swap/agents/referee/`)
`enum2.cpp`, `check2.py`, `run2.py`, `dynamics2.py`, `dynamics2_focus.py`, `swapcheck2.py`, `run_all2.sh`;
outputs `named2.out`, `struct2_1.out`, `random2_1.out`, `dynamics2_*.out`, `swapcheck2.out`, `rows2_*.json`.
