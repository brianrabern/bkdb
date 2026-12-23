# Referee report 6: Theorem T′ (`hist/CANONICAL.md`), second independent reading (2026-12-19)

Reader: an agent that had not seen the work. REPORT5 was opened only after sections 1–8 below were settled.
No existing file was edited, nothing committed. Line numbers are those of `CANONICAL.md` unless a file is named.

**Bottom line.** I could not break any step of the chain Lemma R → Lemma H′ → Proposition D → Propositions E, F,
for any even L ≥ 4, and I could not build a scenario that escapes it. The statement of Theorem T′ is missing
hypotheses that its proof uses (G1, G4). Three sentences outside the chain are wrong or out of date (E1, E2, E3).
No step of the chain rests on a solver run; no instance of any configuration of §8–§14 exists, so the result is
reading only: three readings now (author, REPORT5, this one), all by agents.

## 1. What was read

* Line by line: `CANONICAL.md` (all 443 lines); `SIZE_FIRST.md`; `SAFE_SLOT.md`; `docs/archive/LEMMA9_AUDIT.md`;
  `docs/archive/K6_REDUCTION.md`; `hist/K2X.md` §1, §2, §8, §9; the paper (`/tmp/cr/cr.txt`) lines 120–603: Definitions
  1–8, Lemma 4 with proof, Lemma 5(a) with proof, Lemma 6, Lemma 7, Lemma 9 with its five claims, start of Theorem 3.
* Skimmed: `K2X.md` §3–§7; the paper's proofs of Lemma 5(b), (c) and Lemma 8 (not used by T′);
  `docs/archive/STOCKTAKE_2026-12-18.md` (first 80 lines); `docs/archive/K2_CLUB_LEMMA9P.md` §3.3–3.4 (rule FE, Pairing);
  header and F6 code of `hist.py`; scenarios `CLO`, `LEFT` in `scen.py`.
* Not read: REPORT.md–REPORT4.md, `twinall/`, the other agents' reports, the rest of `K2_CLUB_LEMMA9P.md`,
  `k2x.py`, the body of `hist.py`.
* Runs (author's engine, one at a time, each under 2 minutes): `scen.py CLO CP=1010 M=22`;
  `scen.py LEFT M=16 EXTRA=1`, also with `HIST_OFF=cat`. Results in §6. I wrote no code of my own: nothing in
  §8–§14 can be reached on a test graph (REPORT5 §3), and the static lemmas already have two implementations.

## 2. Chain, step by step (my verdicts)

| Statement | Lines | Verdict | Uses |
| --- | --- | --- | --- |
| Named neighbourhood | 18–26 | correct | S3F, Lemma 4(1),(5) in the view of each unmoved member |
| Parity Lemma, mate-edge remark | 28–38 | correct (not needed by T′) | start convention |
| Canonical history | 45–47 | correct | components of P3 never merge; an entrant is adjacent to both ends |
| Lemma R (a), (b), (c) | 49–60 | correct | L ≥ 3 for "internal"; start convention for "e has a sender" |
| Lemma G | 67–72 | correct | exchange n ↔ e with a uncoloured |
| S_n ⊆ {e, b1, b2, x_{L−1}} | 161–162 | correct | entrants never move |
| K2 preference ⇒ b1 ≁ b2 | 206–210 | correct | see N6 |
| Lemma H′, steps 1–5 | 381–402 | correct | rule C′, Lemma G twice, 5(a); step 4 not needed (N1) |
| Proposition D, steps 1–8 | 226–260 | correct | start convention in step 2 (G2); tie partition Q |
| "np goes to P_1" | 277–278 | correct | L ≥ 4 in the order (e, np, n) |
| Lemma 5(a), component form | 281–284 | correct | colouring only |
| Proposition E, steps 1–5 | 286–300 | correct | H′, b1 ≁ b2 |
| Order (e, np, n), three bullets | 310–319 | correct and exhaustive | H′, b1 ≁ b2 in bullet 1 |
| "c_1 in Γ, c_L in T_0, c_L leaves after np" | 321–324 | correct | H′ and the Pin, no twin |
| K5 and "two histories" | 324–330 | uses the twin assumption; outside the chain (G5) | — |
| Proposition F | 332–343 | correct | 8-colouring |
| Theorem T′ | 415–416 | follows, with the hypotheses of G1, G4 added | — |

Checks I made that the text does not spell out:
* Lemma R(b), all pairs. By the "ends" argument alone, x_j can be an unmoved mate of x_i (i < j) only for
  (i, j) = (0, L−1), (0, L), (1, L). Consecutive pairs are never among these when L ≥ 4, so origin parts
  alternate, and parity leaves only (0, L): the mate pair is (e, x_L). So (c) is right.
* Mode II forces u ∈ E: at t0 the K4 E has one moved member (start convention) and e, n, np unmoved; an
  activation of {u, n, np} before T would send n or np. So the K4 at T is {w, n, u, np} with the same u, and e ~ u.
* Mode I has exactly the two orders: e, n are original members of one club X, X has three original members, E is
  X's first or second activation, and by Proposition D the K4 at T has three moved members, so T is X's third.
* D step 7: w ≠ c_1 because c_1 moved at s_1 and w moves immediately before T, with the entry of x_1 in between.
* F, second bullet: e has in P_0 − np only α1, n and at most two more vertices, none in the K3 {α2, α1, n}; give e the
  colour of α2 and rename colours in the other components. Valid whether the two extra vertices are adjacent,
  in one component or in two.

## 3. Findings

### E1. ERROR, not in the chain. §5, lines 111–113
Claim: "its leftover is never refilled: the first refill is a twin move (C4)".
C4 says this only for the first refill of the whole sequence. By C2 a twin-free exit can be refilled by a vertex
x ≁ y once two neighbours of y have entered one component, and §13(a) of the same note says so.
Fix: restrict the sentence to "is not the first refill of the sequence", or delete §5. Nothing uses it.

### E2. ERROR (stale computed claim), not in the chain. §9 table line 218; §10 lines 265–267
Claim: "`scen.py CLO CP=1010 M=22` … CLEAN (324 s)".
With the engine as it is now (`hist.py` of 19 Dec 01:08) the same command gives INFEASIBLE in round 2 (114 s;
229 exchange nogoods, 17 of them virtual moves; 1 catalogue nogood). The stored candidate
`logs/CLO_II_B_1010_M22.json` is not a valid configuration by the note's own facts: at moment F, e is adjacent to
u and np, not to w, {w, u, np} is a K3 full component of P_0, and e has exactly four neighbours in P_0 (c4, u, np,
one unnamed). That violates Lemma 5(a) (Proposition D, step 2). So the old "CLEAN" came from a fact the engine did
not impose at that moment, not from the two-step exchange being out of its reach.
Fix: replace the row and the paragraph at 265–267. The new refutation uses a catalogue nogood, so it is not an
ω-free confirmation of Proposition D either; D still rests on the hand proof alone.

### E3. NOTE (stale). §11, lines 345–347
Claim: "With one further neighbour the engine reports a consistent candidate".
Now: `scen.py LEFT M=16 EXTRA=1` is INFEASIBLE in round 1 (24 exchange nogoods, 8 catalogue nogoods); with
`HIST_OFF=cat` still INFEASIBLE with 2 clique nogoods (the K6 ban that cannot be switched off). So the engine
refutes it only through K6 cuts; the ω-free statement rests on the second bullet of F by hand (checked, §2).
The scenario has one extra P_0-neighbour of e; the hand argument also covers two.

### G1. GAP (statement). Theorem T′, lines 415–416
Claim: "no path club on L ≥ 4 vertices is ever exhausted".
The proof uses, and the statement omits: (i) the start convention (lines 10–14; needed in Lemma R(b),(c),
Proposition D step 2, the two orders of mode I); (ii) that C′ is applied at every fresh long cycle with nothing
overriding it (G4); (iii) Π compared over all admissible partitions with |S3| maximum, whatever |P_0|, |P_1| (N2).
"Ever exhausted" is the same as "is the first bad event", since the sequence ends at a bad event; the proof does
not need more (§7).
Fix: add (i)–(iii) to the statement, as Theorem T has for (i).

### G2. GAP (one sentence missing). Proposition D, lines 230, 235–236
Claim: "it has u, np in the K3 component {w, u, np}".
e ~ u needs u ∈ E. True under the start convention (§2 above), not said. Without it step 2 and step 4 fail
(REPORT5, G1, second bullet).
Fix: add the sentence.

### G3. GAP (one sentence missing). §11, line 277
Claim: "Mode I has two orders in which the club {e, n, np} loses its vertices".
Needs: three original members, E is the first or second activation, T the third. True (§2 above), not written.
α1 may be the start vertex; every use of α1 (adjacent to e, n; member of the K3) holds for it.

### G4. GAP (rule set not fixed in one place). Rule C′, lines 375–379; `LEMMA9_AUDIT.md` §5; `STOCKTAKE` gap 5
Claim: "choose one whose club A is not joined to e, if there is one".
`K2_CLUB_LEMMA9P.md` §3.3 states FE for every available move ("does not exhaust its target club"), and the
stocktake still lists FE among the rules. If FE applied to exits from a long cycle and took precedence, an end
could leave for a club joined to e because the other end's club would be exhausted by the arrival, and step 3 of
Lemma H′ (A_L = A_1) would have no basis. The table in `LEMMA9_AUDIT.md` §5 has no FE on cycles, so under that
table there is no conflict; L9 and K2X do not use FE (K2X line 57: not encoded).
Fix: say in `CANONICAL.md` that the rule set is exactly the audit's table, that FE survives only as the order of
P3 targets at a K4 where S3F fails, and that C′ is unconditional.

### G5. GAP (text contradicts itself, chain unaffected). Line 413 against lines 279 and 324
Claim: "Lemma H was the only place the twin assumption entered".
Line 324 uses it directly ("Pin, twin") to get the K5 {e, c_1, x_1, w_c, w_d} and the "two histories". Under T′
that paragraph is not available. Proposition F does not use it: F needs np ~ c_1, c_L; c_1 in P_1; c_L leaves
after np; e ≁ α2; the P_0-neighbours of e at τ lie in {α1, n, w_a, w_b}. All of these follow from H′, the Pin and
the case split. Also "w_e" (line 341) is never defined (it is the second of w_a, w_b), and the header of §11
(line 279) still lists the twin assumption.
Fix: mark lines 324–330 as valid under Theorem T only; define w_e; change the header.

### N1. NOTE. Lemma H′, steps 2, 4, 5 (lines 389–402)
Step 4 is not needed. The K4 {c_1} ∪ W is active right after c_1's exit, so any z ∈ W may be taken as the
uncoloured vertex; c_L then has exactly two neighbours in P_1 (W − z; c_1 ≁ c_L), and the exchange of step 5 goes
through with z in place of a. What the proof needs is only: both ends have profile (4, 3, 2) (step 1), A_1 is
joined to e (step 2), A_L = A_1 (rule C′). "Never moved" (line 392) is proved only as "in P_1 at t0 and at r_1";
that is enough. The same wording in D step 7 (line 254).

### N2. NOTE. Lemma H′ step 5, line 402
Claim: "the sizes are unchanged".
|P3| is unchanged; P_1 gains c_L and P_0 loses n. This is the only exchange in the chain that changes |P_0|, |P_1|.
It is a competitor because Π is defined over all admissible partitions (`SIZE_FIRST.md` line 12). `SIZE_FIRST.md`
line 15 ("partitions of the same part sizes") and Lemma G's "with the same sizes" suggest a narrower comparison;
say once that only |S3| is fixed.

### N3. NOTE (other link, cites this one). `LEMMA9_AUDIT.md` lines 70–75
Claim: "c_{j+1}, which was an inner vertex of the path x_i entered".
False for (i, j) = (0, L−1): c_L is an end of the fresh club. "inner unless i = 0" is false for i = 1: e is an end
of the path x_1 entered. Both pairs have different origin parts (Lemma R(b)), and the two sends of L9 come from one
club, so the conclusion stands. Fix: cite the alternation.

### N4. NOTE. Definition of Π
`SIZE_FIRST.md` line 12 has a third criterion c (components); `CANONICAL.md` line 6 has two; `K2X.md` §8(b) adds
"fewest degree-8 vertices in P3". Nothing in the T′ chain uses c or the degree-8 count, and the tie partition Q of
Proposition D needs only (|S3|, σ). State one definition; if both c and the degree-8 count are kept they need an
order, and no proof may use c in a tie partition.

### N5. NOTE. Computations and L
Every run cited in §4, §9, §11, §14 is a skeleton with L = 4 and a few moments. The hand proofs use L only through:
c_1 ≁ c_L; c_2 ≠ c_L; a leftover has at least 3 vertices (R(b), H′ step 2); e ≁ x_{L−1}; x_{L−2} ≠ e (D steps 3,
4); x_1 ≠ x_{L−1} (np → P_1). All hold for every even L ≥ 4. Nothing is proved for a 5-cycle and then asserted.

### N6. NOTE. §8, lines 206–210
Claim: "B is a long path component, and under canonical exit it loses b1 first".
Only b1 ≁ b2 is used later, and that holds for any B on at least 4 vertices. The K2 cases are complete: a K2
component whose entry does not exhaust it is excluded by the preference at t0; a twice-entered one has no vertex
that can leave. (A long leftover has an entrant at one end, so it is excluded too; B is in fact fresh.)

## 4. A. Does the proof cover every way a path club is exhausted first?

| Case | Covered by | Remark |
| --- | --- | --- |
| 2k vertices, every k ≥ 2 | all steps are for general L | N5 |
| first refill not a twin move | Lemma H′ (no assumption on the first refill) | only H used it inside the chain (G5) |
| first refill of the club is not the first of the sequence | same | — |
| n bound to the club itself | H′ | needs rule C′ |
| n bound to a K2 club, fresh or entered once | K2 preference at t0 | — |
| n bound to a twice-entered K2 leftover, or a long leftover | an entrant end never leaves P3 | N6 |
| n bound to another fresh path club | E, F | b1 ≁ b2 |
| e from P_0 or from P_1 | symmetric | origin parts alternate |
| cycles of length 7 and more | general L | — |
| a 3-part club exhausted on the way (D step 8, H′ step 4) | the sequence stops before T | stated in the text |
| E is the first K4 of the sequence | start convention: α1 = start vertex | G2, G3 |
| np unmoved at T (mode II) | D | hand only |
| np left before e, or between e and n | E; bullets and F | exhaustive (§2) |

I found no way to exhaust a path club that is outside this table.

## 5. B. Exchange arguments

| Where | Exchange | Admissible because | Contradicts |
| --- | --- | --- | --- |
| Lemma 4(1) under size-first | shift the uncoloured vertex along a shortest path to a vertex of degree > r | greedy colouring along the path; sizes unchanged | σ minimum |
| Lemma G | a uncoloured; n → P3, e → P_0 | e has ≤ 2 neighbours in P_0 − n; n has ≤ 1 in P3 − a − e | σ minimum (−1), all sizes equal |
| H′ step 5 | z ∈ W uncoloured; c_L → P_1, n → P3 | c_L has 2 neighbours in P_1; n has only e in P3 − c_L | σ minimum (−1), |P3| equal (N2) |
| D step 3 | n uncoloured → x uncoloured; n, np → P3; e → P_0 | {n, np} a K2 component; e has k ≤ 2 neighbours | σ minimum (k − 3) |
| D step 4 | the same with k = 3 | {u, w} a K2 component, g elsewhere | nothing: tie; Lemma 4 then holds in Q |
| 5(a), component form | colour around a | ≤ 2 neighbours in each component | 8-colourability |
| F | np → P3, e → P_0 | c_L and g separated by e; e takes α2's colour | 8-colourability |

No exchange enlarges P3 in the chain (C1 is used only in remarks). Lemma 4 in Q needs only that Q is admissible,
size-maximum and σ-minimum; I re-derived Lemma 4(1) for such a partition. The paper's Lemmas 5(b), (c), 6, 7, 8
are not used by T′; Lemma 5(a) is used in the component form, whose proof is the paper's.

Words that hide a step, all checked and found sound: "The same holds for n" (233–234); "as in Proposition D,
step 2" (290); "steps 3–5 above go through unchanged" (312–313: yes, with N_1(n) ⊇ {x_{L−1}, α2, α3} at t0);
"The same for c_L" (387); "every statement above holds for whichever end leaves first" (378–379).

## 6. C. Solver support

No step of R → H′ → D → E, F rests on a run. Runs touch: Proposition C (not in the chain), two fully named
sub-cases of Lemma H (replaced by H′), one sub-case of E (B on four vertices, L = 4), the single moment of F with
no further neighbour, and H′ at L = 4 (through K6 cuts, as the note says). Lemma R(c), H′ for L > 4, D, E in
general, the bullets of (e, np, n) and F with further neighbours have no run and no instance.

"Consistent" statements and whether the theorem needs them refuted:
* §6: forced first refill, exhausted 5-cycle as one picture, one canonical swap. Not needed.
* §9: mode II skeleton (CLO). Needed (Proposition D refutes mode II). The CLEAN result is stale: E2.
* §11: LEFT with a further neighbour. Needed (F). Stale: E3.
* §14: H2 with c_L not joined to W. Not needed: under C′ that case is the other end leaving first, and step 2
  alone then contradicts "not joined".

## 7. D. Rules

* S3F, the order of P3 targets at a K4 where S3F fails, canonical exit and C′ act on different active components
  or are nested, so they can be followed together; the invariant of `LEMMA9_AUDIT.md` §5 is right. The one
  unsettled point is FE: G4.
* Rules used and when: K2 preference at t0 (S3F fails there, since e enters P3); C′ on the first cycle; canonical
  exit for c_L after x_{L−1} (D step 8); S3F failing at every sender. None is used where another has priority.
* "Each vertex moves once" is used as: an entrant stays in P3; a vertex in P_1 at two times did not move in
  between; a moved vertex of a 3-part lies in a K3 component unless its K4 is active. All valid.
* "No earlier bad event" is used only as "the sequence reached T". Where a K4 might have no unmoved vertex the
  text says the sequence stops. Nothing needs more than "first bad event".

## 8. E. Consistency with L9 and the K2 computation

* Same partitions: all three use size-maximum, σ-minimum. The engine's F6 is between the 3-parts only
  (`hist.py` lines 309–313), which keeps |S3|; consistent with `SIZE_FIRST.md`.
* Same start: the start convention is assumed by all three (K2X line 50; L9 §3).
* Lemma λ (K2X §8(b)): its proof is right, and in fact gives more (no vertex of an entered component has degree 8:
  take it as the uncoloured vertex). T′ holds for every Π-minimum start, so the extra choice costs nothing.
* Rules: L9 uses canonical exit and Lemma R(b) for a path-club partner (N3); K2X uses S3F and the start convention
  and encodes neither FE nor the K2 preference, so it holds under any further rule. T′ needs the K2 preference and
  C′. The common rule set is the audit's table plus C′ plus λ's start.
* Combination: a rule-following sequence is finite and ends only at a bad event; the three kinds of bad event are
  the three exhaustions (with the start convention); each link says "not the first". The logic of the combination
  is sound. I did not referee L9's Claims 1–5 or the 189 cases of K2X; "no club is ever exhausted" is as good as
  the weakest of the three.

## 9. REPORT5: agreement and disagreement

Agree: every verdict of its table; G1 (now closed by the start convention, lines 10–14, and I confirm the note
then stands); E2, E3 (corrected in place, lines 184, 194); all five steps of H′ with the corrected reason in
step 2; that E and F use H only through "n is adjacent to no c_j"; that the twin is used directly at line 324.
REPORT5 asked for that paragraph to be marked; it is not, and line 413 still says the opposite (G5).

Add to REPORT5: E1 (§5, which it did not read); E2 and E3 (two "consistent" results that the current engine
refutes, and a stored candidate that violates Lemma 5(a)); G4 (FE against C′, listed there as "not checked");
N1 (step 4 of H′ is superfluous; REPORT5 (c) notes that step 5 uses only the static fact); N2; N3; N4.

Disagree: nothing of substance. One difference of emphasis: REPORT5 calls T′'s wording issue a matter of "fresh"
components; I count the missing start convention and rule precedence in the statement as a gap (G1).

## 10. Verdict

Is Theorem T′ established by what is written, for all path clubs? **Yes as a hand argument, once its statement
carries the hypotheses its proof uses** (start convention; rule set fixed as the audit's table with C′
unconditional; Π over all admissible partitions with |S3| maximum). With those, every step of Lemma R, Lemma H′,
Propositions D, E, F is justified by an earlier statement, by Lemma 4 or 5(a) of the paper as they read, or by an
explicit exchange whose admissibility and target I checked; the case analysis is exhaustive for every even L ≥ 4,
for twin and non-twin refills, and for every kind of club the returning mate can be bound to. What is missing is
not a step but evidence of another kind: no configuration of §8–§14 occurs in any test graph, the engine runs are
L = 4 skeletons and two of the note's negative results are out of date, and all three readings are by agents. By
the project's own rules the status is "argued", not "proved"; a person's reading or a formalisation of the six
exchanges in §5 is what would change that.
