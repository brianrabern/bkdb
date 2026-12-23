# Referee report, round 5: `hist/CANONICAL.md` §1–§13 (2026-12-18)

Scope: line-by-line reading of the named statements, a must-fail analysis, and brute-force tests with new code
(`r5_core.py`, `r5_static.py`, `r5_dyn.py`, `r5_control.py`; independent of `check.py`, `enum*.cpp`, `hist.py`).
No existing file edited, nothing committed. Two cores at most, every job under 10 minutes.

**Bottom line.** I could not break any step of the chain R → H → D → E, F. Every numbered step checks out by hand
*provided the start of the sequence is handled by a convention the note never states* (gap G1). There are two wrong
or overstated sentences in §8 that the chain does not use (E2, E3). Nothing in §8–§11 could be exercised by
computation: the configurations do not occur in any test graph. The must-fail test has no power against §8–§11.

## 1. Verdict table

| Statement | Verdict | Where |
| --- | --- | --- |
| §1 Named neighbourhood | correct | uses S3F, so "for any rules" is loose wording |
| §1 Parity Lemma, mate-edge remark | correct, given G1 | fails for a start vertex placed directly in P3 (no sender) |
| §2 Lemma R (a), (b), (c) | correct, given G1 | (b), (c) need e to have a sender K4 |
| §3 Lemma G, the d_0(e) = 4 variant, consequence (A)/(B) | correct | "exactly two" can be "at least two" |
| §4 Proposition C | correct | — |
| §8 Pin | correct | it is Lemma 4(1) |
| §8 S_n | correct | — |
| §8 Lemma H, steps (i)–(v) | correct | (iv)–(v) checked; see §2.4 |
| §8 Activation rules | **one sentence wrong** (E2), not used | "S_n = {e, x_{L−1}} … is the exhausting moment" |
| §8 Last K4 (mode II), K5 | correct, given G1 | superseded by Proposition D |
| §8 Summary "b1, b2 end in P_1" | **overstated** (E3), not used | proved only in mode II and where e is joined to the last K4 |
| §8 K2 preference ⇒ B long | correct | — |
| §10 Proposition D, steps 1–8 | correct, given G1 | step 2 needs u ∈ E; steps 3, 4, 8 verified (§2.3) |
| §11 Lemma 5(a), component form, and corollary | correct | — |
| §11 "np goes to P_1" | correct | — |
| §11 Proposition E, steps 1–5 | correct, given G1 | — |
| §11 Order (e, np, n), bullets 1–3 | correct and exhaustive, given G1 | — |
| §11 "More about the configuration left" | correct | "exactly one of x_1, w_d" uses ω ≤ 5; not in the chain |
| §11 Proposition F | correct | both bullets verified (§2.5) |
| §12 Theorem T, statement | **gap** (G1, G4) | hypotheses missing: start convention, e has a sender |
| "ω ≤ 5 is not used in the chain" | correct for the hand proofs | the engine always forbids K6 (§4.4) |

## 2. Errors and gaps

### G1 (gap, global). The start of the sequence
The note assumes every K4 has an arrival that has moved, so a club has three unmoved vertices and E = {u, e, n, np}
with u moved. `docs/archive/K2_CLUB_LEMMA9P.md` §2, §5 uses the Cranston–Rabern convention instead: the first active
component has only unmoved vertices and may lie in P3 ("Z active at time 0" is a separate case there). Under that
convention three things are uncovered.

* **E is the first K4, E = {v0, e, n, np}, v0 the start vertex, unmoved.** The club has four unmoved vertices.
  Orders (e, v0, np, n) and (e, np, v0, n) end in a K4 {α3, α2, α1, n} with no α in E. Then "e ~ α1", the first
  line of the (e, np, n) analysis and step 1 of Proposition E, is false, and N(e), N(n) contain v0 as an extra
  vertex outside P_0, so the counts in E steps 3 and 5 change.
* **Mode II with v0 gone.** K4 at T = {w, α, n, np}. Proposition D step 2 has only np in the K3 component; in step 4
  the three neighbours of e in P_0 − n − np may form one K3 component, and then the tie exchange is not admissible.
  Steps 1 and 3 (k = k_1 = 3) survive.
* **e is the start vertex placed directly in P3.** It has no sender, so Lemma R(b) for j = 1, Lemma R(c) and the
  Parity Lemma have no basis at e, and its mates need not have profile (3, 4, 2).

Fix: state that the start vertex is placed in a 3-part and counts as moved. Then the note stands as written.
Not verified: that this convention is compatible with [L9-3part] and the K2-club lemma, which were written for
the other one.

### E2 (wrong sentence, harmless). §8 "Activations"
"S_n = {e, x_{L−1}} occurs only after c_L has left: that is the exhausting moment." Not necessarily. If np is
unmoved with exactly three neighbours in P_1, S3F moves np and n survives. That is the order (e, np, n) with np
leaving after c_L. Nothing later uses the sentence; Proposition F gets "c_L leaves after np" from Lemma H.

### E3 (overstatement, harmless). §8 summary
"the vertices b1, b2 end in P_1 in K3 components" is proved in mode II, in Proposition E step 3 and in bullet 1 of
(e, np, n). It is not proved when e is not joined to the last K4: a b_i that moves to P_0 arrives at n's club by the
Pin (b_i ~ n), so α2 or α3 can be b_i. Bullets 2–3 and Proposition F do not use the claim.

### G4 (statement). Theorem T
Add: the start convention of G1; e enters from an active K4. "L even" is automatic. The hypothesis x_1 ~ c_1 is
used only in Lemma H (ii), as the note says.

### Points the author asked about
1. **(i) D step 4, Lemma 4 in Q: correct.** Lemma 4(1)'s proof shifts the uncoloured vertex along its component and
   compares only with partitions of the same part sizes. It needs the partition to be admissible, size-maximum and
   σ-minimum, nothing about how it was reached. Q is admissible (n, np form a K2 component because their
   P3-neighbours at T are exactly e, x; (P_0 − np) + e is 3-colourable because u, w lie in a K2 component and g in
   another), has the same |P3| and the same σ. x has x_{L−2}, n, np in the new P3, so profile (3, 3, 3). The third
   criterion c of SIZE_FIRST is not needed.
2. **(ii) D step 3: correct.** Lost: np–u, np–w, e–x_1, x–x_{L−2} (distinct since L ≥ 4). Gained: n–np and k
   (resp. k_1). At T the only P3-neighbour of e is x_1, n is uncoloured, so the other six neighbours of e lie in
   P_0 − n − np or P_1: k + k_1 = 6.
3. **(iii) D step 8: correct.** The arrival into x's K4 moved after t0; s, s′ were in P_1 at t0 and x is unmoved,
   so the arrival is q. c_L's exit is the next move (only unmoved cycle vertex), c_L ~ s, and s's component is then
   {s, s′, q}. In {c_L, s, s′, q} only s, s′ can be unmoved; a leaver leaves P_1, against step 7.
4. **(iv) H (iv)–(v): correct.** d_0(e) = 4 with u, n, np in P_0 (no activation of the club, by (iii)) and c_1 in
   P_1 puts exactly one w in P_0. w′, w″ are in P_1 at t0 and at r_1, so they are not arrivals after t0; they are
   m, m′. Hence x_1 left first and r_1 = t0 + 2, and no move took w to P_0.
5. **(v) F: correct.** At τ the club's component is a leftover c_{j+1} … c_L e x_1 … x_{j−1}; g is not an original,
   so c_L and g are separated by e. In P_0, e has α1, n and at most w_d, w_e; e ≁ α2 because its P_0-neighbours
   after T are α1 and the K3 component T_0. w_d, w_e are moved vertices outside the active K4, so their components
   can be permuted independently.
6. **(vi) "moved vertex in a 3-part lies in a K3 component unless active": every use is valid.** H (iv) (c_1 at
   r_1, active component in P3); E step 4 (np, b1, b2 in P_1, active K4 in P_0); E step 5 and bullets 2–3 (after
   the entry of n, active component in P3); F (w_d, w_e in P_0 at τ, not in the active K4).
7. **(vii) exhaustive.** After T, e has α1 and 2 or 3 more neighbours in P_0. By 5(a) it is joined to
   {α3, α2, α1} (bullet 1) or has three neighbours in one other component, hence 4 in P_0 and 3 in P_1; then
   T_n ∋ np (bullet 2) or not (bullet 3).
8. **(viii)** Mode I / II is exhaustive for a club with three unmoved vertices. E with an earlier arrival in place
   of an original is the order (np, e, n), covered by Proposition E; Lemma H and §3 do not need np unmoved. The
   start-vertex cases break things: G1.

## 3. Must-fail findings

**What uses Δ = 9 and (3, 3, 2).**

| Step | Uses | Carries over to (r_0, r_1, 2) with Δ = r_0 + r_1 + 3? |
| --- | --- | --- |
| Named neighbourhood, Parity, Lemma R | degree = r_0 + (r_1 + 1) + 2 | yes, verbatim (mates = neighbours inside the sender) |
| Lemma G, Proposition C | no degree bound | yes, verbatim |
| (A)/(B), activation rules | d_0(e) ≤ 4, profile (3, 3, 3) | yes |
| Pin as used ("arrives at n's club, so adjacent to n") | sender and receiver are K4 / K3 | **only for 3-parts** |
| Lemma H (ii)–(v) | K4 {c_1, x_1, m, m′}; nine named neighbours of e | no |
| Proposition D | k + k_1 = 6 generalises (Δ − 3 = r_0 + r_1); steps 2, 4–8 use K3 clubs in both parts | no |
| Lemma 5(a) corollary, Propositions E, F | "joined to a K3"; c_1 ≁ c_L in a K3; deg np = 3 + 3 + 3 | no |

So §1–§4 hold verbatim at (3, 2, 2), Δ = 8 and (2, 2, 2), Δ = 7. They are harmless there: they only say that an
exhaustion needs a returning mate. §8–§11 do not go through verbatim: with a 2-part in place of a 3-part the
other active components are odd cycles, an arrival is adjacent to two ends only, and "moved vertex lies in a K3"
has no analogue. They exist only at r = (3, 3, 2), which forces χ = 9.

**Known examples.** In every C5 blow-up I tried, no size-first partition has a path component with ≥ 4 vertices in
the designated 2-part: C5[K3] at (3, 2, 2) (4,860 partitions), C5[32323] at (2, 2, 2) (2,754) and (3, 1, 2) (648),
C5[22223] at (2, 1, 2) (504), C5[22221] at (1, 1, 2) (136), and the 9-chromatic near-misses C5[43433] (Δ = 10,
14 of 17 vertices of degree 9; 13,104 partitions) and K1 ∨ C5[K3] (2,160). σ-minimality picks 2K2 over P4. Path
clubs do not exist there, so Theorem T cannot conflict with them, and it gives no clique by itself.

**Consequence.** The must-fail test is vacuous for §8–§11. An error there could not be caught by a smaller Δ. The
burden of failing at Δ ≤ 8 stays with the K2-club lemma and [L9-3part], which use ω ≤ 5.

## 4. Computations

### 4.1 Static tests on all size-first partitions (0 violations)
324,142 partitions: 19 named 9-chromatic instances at (3, 3, 2) (28,442), 68 scaled-down named instances (19,113),
18,364 (graph, r) instances from random vertex-critical graphs on 7–13 vertices (276,587; 27 of them at (3, 3, 2)).

| Test | Tests | Violations |
| --- | --- | --- |
| Pin / Lemma 4(1) (exactly r neighbours ⇒ K_{r+1} or odd cycle) | 292,981 | 0 |
| Lemma 5(a), component form | 266,316 | 0 |
| Its corollary (two K_r components) | 129,593 | 0 |
| Lemma G, general r | 44,320, of which 2,962 tight | 0 |
| d_0(e) = r + 1 variant | 13,076, of which 207 tight | 0 |
| Proposition D steps 3–4, static form | hypothesis occurred **0** times | — |

Lemma G is tight only in the random graphs. In the named 9-chromatic graphs an active cycle of length ≥ 5 occurs in
552 partitions, all in joins with a clique, where n is adjacent to the whole cycle. With the hypothesis
d_j(e) ≤ r_j dropped the conclusion fails 660 times, so the hypothesis is needed.

Control (`r5_control.py`, 208,554 size-maximum partitions that are not σ-minimum): Lemma G fails 1,433 times in
26,022 tests and the Pin 79,864 times in 208,468. The tests can fail.

### 4.2 Move sequences under the note's rules (0 violations)
Start vertex placed in a non-P3 part and counted as moved; S3F, K2 preference, canonical exit, generalised to
(r_0, r_1, 2). 1,261,400 random walks, 1,043,237 moves.

* Every state stayed in the enumerated size-first set.
* Named neighbourhood: 30,037 tests on members of degree ≤ r_0 + r_1 + 3, 0 violations.
* 11,334 entries into never-active path components with ≥ 4 vertices, 9,187 exits from long cycles, **4 refills**
  of a long club (all twin moves; Lemma R(b) held in all 4). **0 exhaustions** of a long club.
* All 4 refills were at r = (2, 1, 2), in two random 11-vertex graphs (`r5_where.py`). At (3, 3, 2) no long club
  was refilled.

### 4.3 Re-runs of the author's engine
Reproduced: `scen.py PURE4 M=20` (round 0 INFEASIBLE), `HIST_CONSEC=1 scen.py CAN UX=E M=18` and
`CAN UX=c1 NCL=1 M=18` (round 0 INFEASIBLE), `scen.py LEFT M=16` (round 1 INFEASIBLE).

### 4.4 A remark on the engine and ω
`hist.py` line 433 rejects every candidate with a clique on ≥ 6 vertices and has no switch for it. Round-0
results use no such nogood. The logged LEFT run used 7 catalogue nogoods; with `HIST_OFF=cat` I get INFEASIBLE in
round 1 from 138 exchange nogoods and 0 clique or catalogue nogoods, so that result is ω-free too. Any later
engine result that converges after clique nogoods is not.

### 4.5 Not verified
* Lemma H, Propositions D, E, F, the Parity Lemma and Lemma R(c): by reading only. No computation of mine
  reached them.
* Lemma R(b): 4 dynamic tests, none at (3, 3, 2).
* The G1 cases: I did not check whether they lead to a contradiction by other means.
* C1–C5 of SIZE_FIRST.md: taken from REPORT2; only Lemma 4(1) under size-first was re-derived.
* Engine runs not repeated: W, EXH, CAN c1 (CLEAN), CLO, CLO Ib (40 placements), the σ-exchange self-test.
* §5, §6, §7, §13 of the note; compatibility of the K2 preference and canonical exit with FE, [L9-3part] and the
  K2-club lemma.
* Δ = 9 itself cannot be tested.

## Files
`r5_core.py` (enumerator and static tests), `r5_static.py`, `r5_dyn.py`, `r5_control.py`, `r5_where.py`; outputs
`r5_static_332.out`, `r5_static_small.out`, `r5_dyn_named.out`, `r5_dyn_random_11.out`, `r5_dyn_random_12.out`.

## Section 14 (Rule C′, Lemma H′, Theorem T′; read after the start convention was added)

Reading only, plus two re-runs of the author's `scen.py H2`. The start convention at the top of the note is assumed.

**Bottom line.** Lemma H′ is correct. One stated reason in step 2 is wrong for the last gap, and the conclusion
still holds. Rule C′ is well defined and conflicts with nothing in §1–§12. Propositions E and F use Lemma H only
through "n is adjacent to no c_j". The engine's H2 result is not ω-free.

| Step | Verdict | Note |
| --- | --- | --- |
| Rule C′ | well defined | "joined to e" is read on the first cycle, where P_1 is as at t0 |
| 1 | correct | (a) below |
| 2 | correct; **one reason wrong** | (b) below |
| 3 | correct | (c) below |
| 4 | correct | (d) below |
| 5 | correct | (e) below |
| Theorem T′ | follows from H′, D, E, F | not verified by any instance |

**(a) Step 1.** Lemma G applies with c_1 as "e" and a = c_L: the first cycle has length L + 1 ≥ 5, c_1 ≁ c_L, n is
in the K3 component M (two neighbours in P_0), n ~ c_1. n has only e in P3 − {c_1, c_L}, so d_0(c_1) ≥ 4. A cycle
vertex has at most 4, and degree ≤ 9 with 2 on the cycle leaves exactly 3 in P_1. Symmetric for c_L. Each end has
exactly one exit.

**(b) Step 2.** Three points.
* *M not active between the exits of c_1 and c_L: true, but the stated reason fails in the last gap.* Between the
  exit of c_{L−1} and the entry of x_{L−1} the leftover is c_L e x_1 … x_{L−2}, and c_L has no P3-neighbour other
  than e. The correct reason for every gap: n would have exactly the P3-neighbours c_L, e, which are adjacent, and
  the leftover has L ≥ 4 vertices, so they are not its two ends (in the last gap it is e that has the further
  neighbour x_1). After x_{L−1} has entered no K4 is active until c_L leaves.
* *e after the first refill.* Lemma G with a = c_2 gives d_0(e) = 4 (n has only c_L in P3 − {e, c_2}). Then e has
  u, n, np in P_0 (M not active), c_L, x_1 in P3 (x_1 ∈ N_b(e) by Lemma R(b), no twin needed), c_1 in P_1 (step
  1). So exactly one of w, w′, w″ is in P_0 and e has exactly c_1, w′, w″ in P_1, a K3 full component by Lemma 4.
* *w′, w″ ∈ A_1 and e joined to A_1.* w′, w″ are in P_1 at t0 and at r_1, so they are not arrivals after t0; the
  club of c_1 consists of c_1, members of A_1 and later arrivals. At t0, A_1 is a K3 component (P_1 does not change
  before c_1 arrives), e has exactly 4 neighbours in P_1 and two of them in A_1; the component form of Lemma 5(a)
  gives a component with three of the four, which must be A_1.

**(c) Step 3.** The rule is well defined. In general an end can have two exits (profile (3, 3, 2)); here step 1
gives each end exactly one. c_1 left for A_1, which is joined to e, so no available exit leads to a club not
joined to e; c_L has an exit, so A_L is joined to e. Two distinct K3 clubs joined to e need 6 neighbours in P_1
and e has 4, so A_L = A_1 = W. What step 5 uses is only the static fact that the three P_1-neighbours of c_L at t0
are W.

**(d) Step 4.** The K4 {c_1} ∪ W must send an unmoved vertex at the next move, and w′, w″ are still in P_1 at r_1,
so it is a (if a has moved the sequence stops, and there is no exhaustion). a has e and c_L among its
P3-neighbours; the leftover is c_2 … c_L e, where c_L is internal, so they are not the two ends and a cannot
enter P3. Degree 9 then forces exactly 3 neighbours in P_0, so the move to P_0 exists. It does not arrive at M, by
step 2. Consequence not stated in the note: a ≠ x_1, so a is the one w of step 2 that is in P_0 at r_1; the two
steps agree.

**(e) Step 5.** With a uncoloured, the only moves since t0 are those of e, c_1, a. c_L's P_1-neighbours are W − a
= {w′, w″} (c_1 ≁ c_L), its P3-neighbours c_{L−1}, e. n has u, np in P_0 and c_L, e in P3. After the exchange:
P_1 + c_L is 3-colourable (two neighbours), (P3 − c_L) + n is bipartite (n pendant on e), P_0 − n is a subgraph,
|P3| is unchanged, a is uncoloured in both. σ: + 2 (c_L in P_1) + 1 (n–e) − 2 (c_L–c_{L−1}, c_L–e) − 2 (n–u,
n–np) = −1. Correct.

**Rule C′ against §1–§12.** No conflict. Canonical exit left the first end and every destination free; C′ only
fixes that choice on the first cycle of a fresh club, and S3F and the K2 preference act on K4s only. I checked each
use of "c_1 leaves first" in §2–§12: Lemma R, Proposition D (uses the last end only), Proposition E (symmetric in
the ends), the (e, np, n) bullets and Proposition F ("c_1 leaves before np", "c_L leaves after np") hold for
whichever end is called c_1. Not checked: that S3F, the K2 preference, canonical exit and C′ can be combined with
FE and the rules of the K2-club lemma.

**Do E and F use Lemma H only through "n ~ no c_j"? Yes.** The uses are: B is a component other than the club
(§8 activations, K2 preference, b_i ∉ N(e) in E step 5); α_i ≠ c_1, c_L because α_i ~ n (E step 2, bullet 1);
γ ∉ {c_1, c_L} (bullet 2); an end arriving in P_0 next to np would be adjacent to n (bullet 3, F). Proposition F
needs from the "configuration left" only T_0 = {c_L, w_a, w_b}, e ≁ α2 and "c_L leaves after np", none of which
uses the twin. The twin assumption is used directly in one place of §11, "c_1 arrived at the component of x_1
(Pin, twin)", which serves the K5 remark and the two histories. That paragraph is outside the chain, but under
Theorem T′ it is no longer available and should be marked so. The header of §11 still lists the twin assumption.

**Theorem T′ wording.** "No path club" must mean a path component with unmoved vertices only at its first entry,
entered under C′; with the start convention every P3 component is of this kind at time 0.

**Re-run.** `HIST_CONSEC=1 scen.py H2 M=18`: INFEASIBLE in round 2, as logged (202 exchange and 36 catalogue
nogoods). With `HIST_OFF=cat` it is still INFEASIBLE in round 2 but with 4 clique nogoods (the K6 ban that
`hist.py` cannot switch off). So the engine result for Lemma H′ uses ω ≤ 5 and does not confirm the ω-free claim;
the hand proof above does not use it. `C4W=0`: consistent candidate after 57 rounds (110 s), as logged.

**Not verified.** Lemma H′ on any instance (none exists in the test graphs); Theorem T′ beyond the reading of its
parts; the compatibility of the rules with the rest of the programme.
