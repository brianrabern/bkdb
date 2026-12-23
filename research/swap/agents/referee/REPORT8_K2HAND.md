# Referee report 8: `docs/archive/K2_HAND.md` and `docs/archive/SENDER.md` §3, §4, §5.1

20 December 2026. Referee: an agent that did not write the notes. Repository read at commit `3a6433a`, read only.
Scripts and logs of this report: `/home/claude/ref8/`. "No gap found" means: I read the line, re-derived it from
the tools the note lists, and could not break it. It does not mean more than that.

## 1. Verdict

1. `K2_HAND.md` §1a, §2, §3, §3a, §3b, §3c: every case and sub-case read line by line; **no error and no missing
   case found**. Every claimed K6 has its 15 edges (listed in §5 below). Every "impossible" has a violated fact.
2. The reduction (patterns I, II, III; R at its 2nd activation → Lemma S; at its 3rd → X1 or X2; j ≤ 2; origin
   pattern 000) is complete as far as I can see. D4 and 6-S(b), which it leans on, I re-derived; no gap found.
3. `SENDER.md` §3, §5.1 and the L = 2 half of §4: no gap found. The L ≥ 4 half of the Witness Lemma was not checked.
4. What I did find: four places where the wording is wrong or under-specified but the inference stands
   (§2 below), and one over-stated theorem in `SENDER.md` §1 (§3, G1). None changes a conclusion.
5. Machine: in the implementer's model, with the K6 clause off and only the K6s that the hand proof names
   forbidden, all 206 cases are infeasible (five ran with virtual moves on, one needed a fact the model lacks).
   This is a consistency test of a model I did not read; it has power on 21 cases only (§5.4).

## 2. Errors

No mathematical error found. Wording errors, each with a repair:

* **E1. `K2_HAND.md` §1a, Lemma S, step (1):** "g is an unmoved member of a K4 that sends into P3, so its two
  P3-neighbours lie in one component (P). One is e, its mate at m1." Two K4s fit the description. At m1 the
  sentence is false (e is not in P3 yet). It is true at m2, where g is unmoved, S3F fails because n is sent into
  P3, and e is in P3. Repair: write "at m2".
* **E2. `K2_HAND.md` §3b (1,1):** "z′ is a q that never moved, so z′ = z = q2". In X1 the departed original o
  is one of the q's and moved before m1; in the third bullet of the same case the note concludes o = q2 = z′,
  so the sentence contradicts its own conclusion. The same phrase is in §3c ("q3 never moved"; there a q may
  also have moved before m1), and (D) is quoted for vertices that "have not moved". What each inference needs,
  and what holds, is "in P_1 from m1 to T3". Repair: replace "never moved" by "in P_1 since m1".
* **E3. `K2_HAND.md` §4:** "In the list of `k2x.py` that is all 189 cases." The implementer's enumeration gives
  191 (pattern III: 82 against 80, `REPORT.md` (a), (d)1) and the difference is unexplained. The hand argument
  does not use a case list, so nothing depends on this sentence; it should not be stated as a fact.
* **E4. `K2_HAND.md` §3c, first paragraph:** "As second entrant: all three entrants come from R, excluded in
  `K2X.md` §1." Inside pattern II the second entrant is e2 ∈ P_1 by definition, so g2 entering {e1, b} is already
  a contradiction; the sentence describes a relabelled case. Conclusion (g2 goes to P_1) stands. Also not said:
  S3F could pick e3 instead of g2 at A2; excluded because e3's one move is its entry.

## 3. Gaps

* **G1. `SENDER.md` §1, boxed Sender Theorem** ("A club R of a 3-part does not send two of its original vertices
  into the same club"). For a K2 receiver the cited arguments prove less: no two of the three entrants of a K2
  club *that is then entered a third time* are mates. Pattern I (mates e1, e2) is refuted in `K2_HAND.md` §2 by
  views at T3 in (i), (iii) j = 2, (iv); `K2_HAND.md`'s own Remark says a proof without e3 is missing. Lemma S and
  Corollary U are T3-free; they leave X1 with α1 paired at t0 (not with D1) and α1 or α2 homed at T. So a double
  send (e1, e2) into a K2 club that is never entered again is not excluded. Not needed for the
  K2 lemma; the box should say "as the first bad event".
* **G2. `K2_HAND.md` Lemma X cites "(Arrivals)" before it is defined, and §2 states Arrivals for pattern I only.**
  The general X1 statement (after n has entered, the view e has g, g′ in the K3 whole component {g, g′, w}) is
  one line and holds; §3b proves it in place. Presentation only.
* **G3. `K2_HAND.md` §3c, (b-ledger):** "At T1 it has … g2 in P_0" presupposes b ~ g2. It is derived before each
  use ((1,0); (1,1) with z′ = g2). The two ledgers also write as if d(b) = 9 ("at most one more, β"; "three
  more"). With d(b) = 8 the count is (3,3) at T1 and falls in the branch "P_0 has exactly three", which ends in
  (F6). So both degrees are covered, but the note does not say so.
* **G4. `SENDER.md` §3, Arrivals:** "e ~ α2 holds when the mates are consecutive entrants (`K2_HAND.md` §2)".
  §2 does pattern I only. Pattern III follows from the next clause (6-S(b) at A2 with u = e3, K2 component
  {e1, e2}, v = e2 ~ α1, z). Holds; citation incomplete.
* **G5. Inputs I did not re-derive and the notes depend on:** Lemma 4(1), (2) under size-first (audits only);
  that a rule-following sequence exists (`LEMMA9_AUDIT.md` §5). Everything else used I re-derived (see §5.3).

Not a gap but worth recording: in Corollary U the hypothesis "α1 homed at t0" of (U2) is not used in the branch
"both paired at T". So **X1 with α1, α2 both paired at T gives K6 = D2 ∨ K_T unconditionally**, and §5.1's list
of what is left can be cut to: X1 with α1 paired at t0 *and* α1 or α2 homed at T.

## 4. Vacuous or redundant cases

None vacuous. Redundant (kept cases that a shorter argument already closes):

* §2 (ii), j = 2: R′ + b = {g1, a, w2, b} has no unmoved vertex, so the sequence stops there; D4 is not needed.
* §2 (ii), (iii) with j = 2, and with j = 1 when g2 is unmoved: a = w1 is adjacent to e2 and g2, both unmoved at
  m1, so Lemma S′ gives K6 = {a, b} ∨ R(m1) in two lines. Appendix A is needed only when g1, g2 have both moved.
* All of pattern I with j = 2: Corollary U1 (author says so).
* Every sub-case where the K4 at m2 has a second unmoved member: Lemma S (author says so).
* §3c (1,1), z′ = q3, c0 = e2: the order of moves forces q_c = w1 and A2 after T2; c0 = the other q forces
  c0 = w1 and A2 before T2. Neither is used.
* Origin pattern 000 is killed by Lemma S directly (g := e3 at m2); D4 is not needed for it.

## 5. Read, no gap found

### 5.1 Tools and reduction

* (V), (C), (J): match `triangle_exch_b`, `virtual_move0/1`, `lemma_6a` as stated in the Lean files and the
  summary of Lemma 4. (J) is colouring only; "at most 4" is 9 − 3 − 2.
* (P): Pairing, `K2_CLUB_LEMMA9P.md` §3.4, read. Every use is on a vertex unmoved at a K4 that sends into P3.
* (D): a vertex leaves a 3-part only from an active K4, and an active K4 arises only from an arrival onto a K3
  whole component. So every component of a 3-part, club or not, changes only by arrival + departure. Uses on
  {q1, q2, q3} (§3b (0,1); §3c (1,1)) are covered by this.
* P3 components: an entrant adjacent to e1 or b has them among its two P3-neighbours, so it enters their
  component. So {e1, b} and {e1, e2} stay whole components between entries.
* D4, re-derived: R′ = R(m2) − e2 is complete to {e1, e2} (mates, Arrivals); at the next activation 6-S(b) with
  u ∈ R′ gives e1, e2 ~ the arrival: K6. No gap.
* 6-S(b) (`K2_CLUB_LEMMA9P.md` §4.2): both steps read; colouring only; no gap.
* Appendix A (7 steps), A′ (5 steps), B: read; no gap. A.4 gives profile (3,3,3) for g, g′; A.5, A.6 use
  Lemma 6(a) on a partition that is only colourable, with C1 for the count; K6 edges checked.
* Mates, binding (I: e2 ~ a; III: e3 ~ b): no gap.
* Trichotomy: an unmoved g ≠ n in K(m2) is an original, so K(m1) = {e, n, g, r}, m1 is R's first activation, R
  is idle in between: Lemma S. Otherwise K(m2) has three moved members, m2 is R's third activation, the third
  original left before m1 (X1) or between (X2). m2 cannot be the first activation (m1 < m2) nor the fourth
  (n is unmoved), so R is not active both before m1 and between m1 and m2. j ≤ 2 for the same reason.
* X1: o is in the other 3-part at m1 (o ~ e; e's P3-neighbours at m1 are D1; o ∉ D1 in each pattern, in
  pattern III because e1 comes from the other part).
* Exits follow entries at once and a leaves before b: forced, the triangle is active and has one or two unmoved
  vertices.
* S coinciding with the club of a or b: no argument assumes otherwise; several derive it.

### 5.2 Case by case

| Place | Hypotheses in force | Result | Split complete? |
| --- | --- | --- | --- |
| Lemma K | e, e′ in the triangle at t < t′; club {v,x,y} → {v,x,v′} | K6 | — |
| Lemma S | unmoved g ≠ n in K(m2); any pattern | K6 | — |
| Lemma X | X1; o, w in one K3 whole component at m1 | K6 | — |
| §2 Arrivals, j = 1 | view e1 at T2 | e1 ~ w1 | — |
| §2 Arrivals, j = 2 | e2's P3-neighbours at A2 are exactly e1, b; virtual entry, view e1 | e1 ~ w1, w2 | — |
| §2 Binding at the exit | p_a = 0 | a = w1 | — |
| §2 (i) | p_a = p_b = 1, any j | K6 (Lemma K) | z′ = z shown |
| §2 (ii) | p_a = p_b = 0 | b joins R′: D4 | — |
| §2 (iii) j = 1 | a = w1, e2 sent at once | appendix A | — |
| §2 (iii) j = 2 | a = w1 at A2, g2 → P_1 | K6 (Lemma K) | g2 ∉ P3 shown |
| §2 (iv) j = 1 | Q1 = {e3, w1, x, y}; b ∉ R′ | c = w1, K6 | c ∈ {w1, e3} both treated |
| §2 (iv) j = 2 | Q1 = {e3, w1, w2, q} | K6 | — |
| §3 Prop. III | R idle between T1 and m1 | K6 | idle / active once: complete, twice impossible |
| §3, active once, p_b = 1 | b joins R, e3 sent at once | appendix A | — |
| §3a, active once, p_b = 0 | c ~ e1, b; c → P_0 | K6 | c → P3 excluded |
| §3b preamble | j = 1 | w1 ∈ {q, a, b}; a excluded; b → A′ | complete |
| §3b (0,0) | w1 = q1 | 5 in P_0 at T3 | — |
| §3b (0,1) | | Lemma S or Lemma X | — |
| §3b (1,0) | | Lemma S, or X1: b must be in P_1 | — |
| §3b (1,1) | | c ∈ {q1, q3}, c0: three bullets, K6 each | complete |
| §3c preamble | j = 2 | g2 → P_1 | — |
| Lemma S′, (F6), (G), Lemma X2, Arrivals II | | as stated | — |
| §3c (0,0) | a, b not arrivals | k = 0, k = 1 (A2 after / before T2): impossible | complete |
| §3c (0,1) | | k = 1, k = 2: impossible | complete |
| §3c (1,0) | | k = 1 impossible; k = 2: (F6) or K6 | b-ledger: both degrees |
| §3c (1,1) z′ = q3 | k = 2 | c0 = e2: K6; c0 = other q: X2 | complete |
| §3c (1,1) z′ = g2, A2 before T2 | | (F6) or K6 | complete |
| §3c (1,1) z′ = g2, A2 after T2 | | (F6); or K6; or X2 | complete |
| SENDER §3 dichotomy | any member of an active K4, moved or not, degree 8 or 9 | (d_1, d_3) ∈ {(3,2), (3,3), (4,2)} | exhaustive |
| SENDER Lemma V | y homed | partition-level; "moves once" is not involved; K − y is a whole component | — |
| SENDER Lemma W, Arrivals | | as stated | — |
| SENDER Lemma H6, X1 and X2 | z ∈ P_1 (shown for K2 receivers) | K6 = H | — |
| SENDER Corollary U1, U2, U3 | | K6 | homed / paired exhaustive |
| SENDER §4, L = 2 | | = Lemma S | — |
| SENDER §5.1 | | list of what is left is correct (can be sharpened, §3) | — |

Checks asked for in the brief, with result:
(c) views: every use of (C), (J) is on a vertex of the active K4 or triangle at that moment, or on the hole of
a virtual partition (Arrivals j = 2, Lemma V, appendix A.5, A.6). (d) "exactly 3 ⇒ K3 whole component" is used
only for views and for movers. (e) degree 9 is used for e1, e2, e3 (unmoved at a K4 that sends into P3) and for
g, g′ in appendix A (derived); a, b are used with ≤ 4 only, b's ledger works for 8 and 9. (f) see (D) above.
Neighbour moved in between, club activated in between, order of events: checked at each step; the places where
it matters are I (i) z′ = z, III "active once", §3c (0,0) (club of a has room for one arrival before T2 only),
§3c (1,0) and (1,1) ("e2 cannot leave when a arrives").

### 5.3 The K6s, 15 edges each

Reasons: M = K4-mates at the named K4; E = entry (entrant ~ both vertices of the K2 component); B = binding /
Pairing; J = (J) at the named view; Z = edge of Z or of a triangle.

* **Lemma S** {e, v, n, g, r, w}: K(m2) = {n, g, r, w} (6); e–v Z; e–n, e–g, e–r M(m1); e–w J(e after entry);
  v–n E; v–g B at m2; v–r J(v at T1 or T2); v–w J(v after entry).
* **Lemma X** {e, n, g′} ∨ C: {e, n, g′} M(m1) (3); C (3); 9 cross by J at m1 from the two neighbours o, w
  (e–o, n–o originals; g′–o first K4; n–w, g′–w M(m2); e–w Arrivals).
* **Lemma K / I (i)** {e1, e2, a, b, z, c}: {a, b, z, c} K4 at b's arrival (6); e1–e2; e1–a, e1–b E; e2–a, e2–b B;
  e1–z, e2–z J(T3); e1–c, e2–c J(T2).
* **I (iii) j = 2** {e1, e2, b, g2, t, t′}: {b, g2, t, t′} (6); e1–e2; e1–g2, e2–g2 M(m1); e1–b, e2–b E;
  e1–t, e2–t J(T3); e1–t′, e2–t′ J(T2).
* **I (iv) j = 1** {e1, e2, a, x, y, w1}: {a, x, y, w1} K4 of a (6); e1–e2; e1–a E; e1–x, y, w1 ∈ Q1;
  e2–a B; e2–x, y from its T3 count; e2–w1 M(m2).
* **I (iv) j = 2** {e1, e2, a, b, g2, q}: e1–e2; a–b; {a, g2, q} K3 at T3 (3); e1–a, b E; e1–g2 M; e1–q;
  e2–a, b B; e2–g2 M; e2–q T3 count; b–g2 B; b–q J(b at T2).
* **Prop. III** {e1, b, e2, e3, c, h}: K(m1) (6); e1–b; e1–e2, e1–e3 E; b–e2 E; b–e3 B; e1–c, b–c J(T1);
  e1–h, b–h J(T2).
* **§3a** {e1, e2, e3} ∨ {c, b, z′}: two triangles (6); e1–c J(T1); e2–c, e3–c original K3; e1–b, e2–b E;
  e3–b B; three edges to z′ by J(T3).
* **Appendix A** {z, z′, p, q, g, g′} and {z, p, q, g, g′, o}; **A′** three K6s: checked, 15 each.
* **§3b (1,1)** {e1, e2} ∨ {b, a, q2, q3} and {e1, e2} ∨ {b, a, q1, q2}: K4 of b (6); e1–e2; e1 to the four
  (E, ledger); e2–a, q, q M(S); e2–b E.
* **Lemma S′ / (F6)** {a, b} ∨ R(m1): K4 (6); a–b; a, b–e1 E; a, b–u, u′ B; a, b–third J(T1).
* **Lemma X2** {e1, e3, r} ∨ C: 3 + 3 + 9 by J at m1 from w1, w2.
* **§3c (1,0)** {e1, e2, b} ∨ {a, g2, q3}: 3 + 3; e1–a, g2, q3; e2–a, g2, q3 M(S); b–a Z; b–g2 B; b–q3 J(T2).
* **§3c (1,1)** {e1, e2} ∨ {b, a, q3, q_c}; {e1, e2} ∨ {b, a, g2, α}; {e1, e2} ∨ {b, a, α, α′}: K4 of b (6);
  e1–e2; e1 to the four (E, ledger, J(T2) for α, J(T1) for α, α′); e2 to three M(S); e2–b E.
* **SENDER H6** H = {e, n, z, α1, α2, α3}: originals (3); K_T (6 incl. n); e–α1, e–α2 (M or hypothesis);
  e–α3 Arrivals; z–α1 (first K4 or A2); z–α2, z–α3 Lemma V.
* **SENDER U** {e, v} ∨ K_T: K_T (6); e–v; e–n; v–n E; e–α1, α2, α3; v–α1, α2 Lemma W; v–α3 J.

### 5.4 Machine tests (`/home/claude/ref8`, the implementer's `model.py` copied, not read in full)

A result here is a consistency test of a model nobody has read. Infeasible fits the hand proof; it proves nothing.

* Reported totals in the notes checked against `oracle/out/*.log`: Lemma S 11 / 57 / 10 of 78; (F6) 116;
  Lemma S′ 6 forced, 52 empty; U1 256 infeasible, hypothesis satisfiable in 9 of 128, 5 candidates without
  virtual moves. All agree.
* `nok6.py`, K6 clause off, stage 3a facts, all 206 cases: 185 infeasible, 21 feasible
  (`nok6_3a_all.log`). The branches where the hand proof claims a contradiction without ω ≤ 5 (§3b (0,0);
  §3c (0,0), (0,1) with a, b not arrivals) are infeasible there; II-51 needs stage 3a, the others stage 2.
* `k6which.py` (pattern II), `k6which2.py` (I, III), `aprime.py`: K6 clause off, **only the K6s named by the
  hand proof for that exit pair forbidden**. Result: all 206 infeasible. On the way: I-4, I-5 (ping-pong) are
  feasible at stage 3a and infeasible with virtual moves (stage 3b), as appendix A needs; the three A′ cases
  (II-38, II-44, II-46) were run at stage 3b only; III-109 is feasible in the model until one
  fact is added that the model lacks (if g2 arrives at R after T1, the departed original is still in R at T1;
  `iii109.py`), then infeasible. The candidate the model gave for III-109 is not a history: both arrivals of R
  come after T1 while its departed original left before S's send.
* Power: the test says something only on the 21 cases that are feasible without the K6 clause. For patterns I
  and III the forbidden sets are all K6s containing a core (e.g. {e1, e2, e3, b}), which is weaker than the exact
  K6 of the note.

## 6. Not checked

* Lemma 4(1), (2) under size-first; the Lean files were read as statements, not compiled by me.
* That the rules can be followed together; Proposition L9; Theorem T′; `CANONICAL.md` (not read).
* `SENDER.md` §4, L ≥ 4 (steps 4 to 8 of Proposition D); §5.2, §5.3, §6. In step 3 only the count k + k_1 = 6.
* `K2_HAND.md` §5 (static lemmas, not used): the split "two adjacent / four independent" is complete; the
  citation (arXiv 1203.5380, Lemma 3.3) and the computed triangle statement were not checked.
* `K2X.md` §3 onwards, `k2x.py`, the 189-case list, `model.py` beyond the hooks my scripts use.
* Lemma λ, FE, the K2 preference, canonical exit: not used by the targets, not checked.
