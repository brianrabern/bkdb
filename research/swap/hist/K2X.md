# K2 clubs with long cycles allowed: a club-local recomputation (2026-12-18, night)

Status: **computed with one implementation (`k2x.py` on `hist.py`), read by agents only, by no person**; the
reduction to cases in §1 and the splits into sub-cases in §9 are argued by hand. **All 189 cases are refuted**, and
the whole computation was re-run on 19 December with the engine as corrected after two referee reports (§11:
`logs/k2x_final4_A.log`, `_B.log`). The earlier logs (§3, §8, §9) come from an engine with unsound clauses and must
not be cited for a case that needed cuts. "CLEAN" means a candidate structure that satisfies every encoded fact; it
is not a graph. "Refuted" means the constraint model has no solution; it is not a proof that a person has checked.

Why: `docs/archive/K2_CLUB_LEMMA9P.md` proves that no K2 club of P3 is exhausted only if every active component of P3 is a
triangle, and its code is lost. Path clubs are now handled separately (`CANONICAL.md`, Theorem T′), so long cycles
are present and the K2 statement has to hold with them. This note redoes the club-local part from nothing, in the
history engine, without any assumption on the rest of P3.

## 1. The cases (argued)

Z = {a, b} is a K2 component of P3. e1 enters, a leaves, e2 enters, b leaves, e3 enters and the triangle
e1 e2 e3 has no unmoved vertex. Take e1 from part 0.

* **Mates.** If two of the entrants come from the same 3-part, the later one was unmoved in that part when the
  earlier one entered, and is adjacent to it; the earlier one's neighbours in that part were its three K4-mates.
  So they are K4-mates, sent by the same club. Three entrants, two parts: the origin parts are 001, 010 or 011
  (patterns I, II, III); 000 is one club sending three times, a K6 (`docs/archive/LEMMA9_AUDIT.md`, corollary).
* **Binding.** A mate that enters second into the same component is adjacent to both of its original vertices
  (its two P3-neighbours at the first entry were the two ends of one path component). So in pattern I,
  e2 ~ a, b, and in pattern III, e3 ~ e1, b.
* **The clubs.** One club R sends two of the entrants, at moments m1 < m2; another club S sends the third.
  R at m1 is {e, e′, g1, g2}. Between m1 and m2 it is activated j times, the last time to send e′; j ≤ 2, or R
  would be active four times. j = 1: R at m2 is {e′, g1, g2, w1}. j = 2: {e′, g1, w1, w2}, and then g2 was
  unmoved at m1, g1 was the arrival, and m1 was R's first activation. S at its moment is {e″, s1, s2, s3}.
* **Coincidences.** A role of R can be the vertex a or b after its exit, or a member of S that changed part in
  between; a member of S can be a, b, or the g2 that left R. Which of these the order of events allows is worked
  out in `k2x.py` (function `instances`); nothing else can coincide, because a vertex moves once.
* **The exits.** a goes to part 0 or 1, b goes to part 0 or 1.

That gives **189 cases**: 36 in pattern I, 73 in II, 80 in III.

## 2. The model

Six states: the sending K4 and the triangle, at each of the three entries. The three partitions are not assumed
consecutive: unnamed neighbours may change part in between, once each. Every member of a sending K4 that is not
pinned at another moment is a **float** there (new in `hist.py`): the solver chooses part 0, part 1, or "hidden in
P3", meaning in a component of P3 none of whose vertices is listed. A hidden float counts as a P3-neighbour and
is treated like an unnamed one in the exchange check. This is what lets the rest of P3 be anything, long cycles
included. A float changes part at most once; an unmoved member of a K4 has not changed part before; a moved one
does not change part after.

Facts: everything the engine imposes at every moment (active component full, Lemma 4, 5(a) in both forms, 6a, F6,
no size-enlarging exchange, no σ-lowering exchange of equal size, no recolouring, no K6, no catalogue graph), and
* S3F fails at each sending K4 (each unmoved member has at least 4 neighbours in the other 3-part);
* each sending K4 has a moved member (start convention);
* a named vertex in a 3-part that is not active sits in a K3 full component (it is, was or will be in an active
  K4, so its club is full);
* in pattern I the members of R at moment 2 never move again (corollary D4 of `docs/archive/LEMMA9_AUDIT.md`);
* when a (or b) is a member of the next sending K4, either that K4 is active right after the exit (the two
  partitions are consecutive: no unnamed neighbour moves, floats keep their parts) or another member arrived later.

Not encoded: FE at the last send, the K2 preference, what the arriving vertices did before they arrived (the
"feeders" of the November proof), the activations of R and S other than the three sends.

## 3. Result

`logs/k2x_final.log`, `logs/k2x_final.json` (all 189, 499 s in total, the slowest 58 s), `logs/k2x_round0.log`.

| Pattern | Cases | Refuted by the facts alone | Refuted after exchange, catalogue and K6 cuts | Consistent candidate |
| --- | --- | --- | --- | --- |
| I (R sends e1, e2) | 36 | 25 | 5 | 6 |
| II (R sends e1, e3) | 73 | 46 | 16 | 11 |
| III (R sends e2, e3) | 80 | 66 | 11 | 3 |
| all | 189 | 137 | 32 | **20** |

So 169 of the 189 ways a K2 club could be exhausted are impossible in this model, whatever else P3 contains.

## 4. The 20 cases left

In every one of them all members of R are vertices of their own, except where a or b is the arrival.

| Pattern | j | a to | b to | Arrivals at R | Also |
| --- | --- | --- | --- | --- | --- |
| I | 1 | 0 | 1 | a (ping-pong; the second entry follows at once) | — ; or b in S |
| I | 1 | 1 | 0 | new | — ; or a in S |
| I | 1 | 1 | 1 | new | — |
| I | 2 | 1 | 1 | new, new | g2 arrives at S |
| II | 1 | 0 | 1 | new | — |
| II | 1 | 1 | 0 | new | — ; or a in S |
| II | 1 | 1 | 0 | b (the third entry follows at once) | — ; or a in S |
| II | 1 | 1 | 1 | new | — ; or a in S |
| II | 2 | 0 | 0 | new, new | — |
| II | 2 | 1 | 0 | new, new | — |
| II | 2 | 1 | 1 | new, new | — ; or a in S |
| III | 1 | 0 | 0 | new | — |
| III | 1 | 0 | 1 | b (the third entry follows at once) | — |
| III | 1 | 1 | 0 | new | — |

These are the generic histories: nothing coincides, and the contradiction, if there is one, has to come from what
happens between the listed moments. That is where the November proof needed its 37 hard instances and their
feeder variants.

## 5. What was tried on the 20 (all negative)

* The consecutive link of §2: already in the final run; the three ping-pong chains stay consistent.
* A rule for the exit from a triangle, relative to the origin part of its entrant: prefer the ping-pong side
  (`RULE=PP`) or prefer the other side (`RULE=AP`). Neither removes a case (`logs/k2x_surv_PP.log`,
  `logs/k2x_surv_AP.log`: 20 of 20 consistent under each).
* Earlier, with only a, b, e1, e2, e3 named (`k2.py`): pattern I is consistent for all four pairs of exits.
* Pattern I without corollary D4 fixing the members of R at the third moment (`D4=0`, `logs/k2x_I_noD4.log`): the
  same 30 refuted and 6 consistent. D4 is still used to exclude coincidences when the cases are listed.

## 6. Checks of the tool

* `float_selftest.py`: a float forced to a part gives the same verdict as the fixed part, on all 16 placements of
  the one-moment exhausted-cycle scenario; floats left free are satisfiable exactly when some placement is.
  0 disagreements. Three older scenarios (CAN UX=E, H2, LEFT) give their recorded verdicts after the change.
* One incident: the σ-exchange cut asserts that the solver's σ expression equals the witness count. With floats
  the expression used literals created after the solve, the assertion fired, and the run stopped (no wrong cut
  was added). Fixed by creating all float literals when the state is built; the final run is after the fix.
* Not done: an independent implementation, a second reading of `k2x.py`, a test graph with a real K2 refill.

## 7. Reading

* The open part of the K2 lemma with long cycles present is now these 20 named histories, not "redo 17,376
  instances with lost code". The lost computation is not needed for the other 169.
* The numbers are not comparable one to one with November's: that model had every activation of X and Y as a
  state and equality variables; this one has three moments, floats and enumerated coincidences.
* Next, in order: (a) for the five j = 2 cases, add the activation in between as a state; (b) the feeder of the
  last arrival (from a K4 of the other 3-part, from a triangle, from a long cycle under canonical exit, where the
  arrival is a neighbour of the cycle's latest entrant); (c) FE and the K2 preference at the last send.

## 8. Second pass (night of 18–19 December): from 20 cases to 5

Everything in this section is **argued by one author and computed with one implementation; read by nobody**.
Five new ingredients, each a statement that holds for every Π-minimum partition or every rule-following sequence.

**(a) Tie closure.** An admissible exchange that keeps |S3| and keeps σ leads to a partition that is again
size-maximum and σ-minimum. So everything that depends on the partition alone holds there too (not: who has moved,
full clubs of named vertices, S3F having failed, Lemma λ's degrees): Lemma 4 for its uncoloured vertex (with exactly 3
neighbours in a 3-part they form a K3 full component; with exactly 2 in P3 each of them has one P3-neighbour), and
again no enlarging exchange, no σ-lowering exchange, no colouring. This is how Proposition D of `CANONICAL.md` was
proved by hand; the engine now does it for every exchange it enumerates (`tie_fact`, and one further step from the
tie partition, `HIST_TIEDEPTH=1`). Test (`tie_selftest.py`): complements of sparse random graphs on 10 and 11
vertices that are not 8-colourable; on 1,787 size-maximum σ-minimum partitions no report at all, on 4,253 size-maximum
partitions that are not σ-minimum a report every time; 20,907 ties looked at (`logs/tie_selftest.log`).

**(b) Lemma λ.** *Start from a Π-minimum partition with the fewest degree-8 vertices in P3. Then every vertex that
leaves P3 during the sequence has degree 9.* Proof: a vertex enters P3 only from a K4 at which S3F fails, so it has
at least 3, 4, 2 neighbours in its own part, the other 3-part and P3: degree 9. A move into P3 puts the entrant in
and takes one cycle vertex out, so the number of degree-8 vertices in P3 never goes up, and goes down when a
degree-8 vertex leaves; but every partition of the sequence is Π-minimum, and the start had the fewest. ∎
This is a free choice of the start, compatible with every other rule. Used here as: a, b, and every named vertex
that is in P3 at one listed moment and in a 3-part at another, have degree 9.

**(c) Facts that were only found one witness at a time, now in the model.** Lemma C1 for every 3-part vertex (two
neighbours at odd distance in a named component, or two P3-neighbours outside the named components). "Joined to
the K3": an uncoloured vertex with exactly 3 neighbours in a 3-part is adjacent to every same-part neighbour of
each of them, and their unnamed same-part neighbours are counted among its own. The vertices hidden in P3 at one
moment induce a bipartite graph, and a hidden vertex may be taken out of P3 in an exchange like a named one.

**(d) Departed originals.** A sending K4 with k moved members is the k-th activation of its club, so k − 1 members
of the original K3 have left before. Such a vertex is adjacent to the entrant, to every unmoved member, to the
other departed ones and to at least one arrival. At R's first listed send and at S's send it is not in P3 (it
would be a P3-neighbour of the entrant, and those are the two vertices of the component, neither of which was ever
in the sending club), so it sits in the other 3-part, in a full club, and never moves again. (At R's second send
the earlier entrant from R is a departed original that IS in P3; the model imposes the constraint only at the two
moments where it holds. Statement corrected after referee report 6 L9, finding 2; the code was already right.) In the model: up to three "ghost" vertices (named vertices that may be absent), and a choice, for each
club, of which named vertices these are. Also: the last arrival at a sending K4 still has its previous home, so it
has exactly 3 neighbours in the other 3-part or exactly 2 in P3. (Referee report 6 L9, finding 3: this follows from
degree counting for every member of an active K4 and adds nothing to the engine; with `GF=0` the five cases it
re-ran, I 6, II 4, II 7, II 8, II 10, are still refuted.)

**(e) The activation in between (j = 2).** The K4 {w1, e′, g1, g2} from which g2 leaves is a fourth listed
partition (`MID=1` after the first entry, `MID=2` after the second): g2 moves by S3F, or enters P3 if S3F fails for
g2 and e′.

Also built, used only to explore: ghosts for *all* neighbours of the entrants (`NAME=e`), which refutes case
III 15 on its own but is slow.

### Result

`logs/k2x_tie.log` (the 20 with (a) alone), `logs/k2x_do.log` (the 14 then left, with (b)–(d)), `logs/k2x_final2.log`, `logs/k2x_final2.json` (all 189 with (a)–(d): 182 refuted, 7 consistent), `logs/k2x_mid.log` ((e) on
the three j = 2 cases among the 7), `logs/k2x_III15_name.log` (case III 15 with all neighbours of the entrants named). **That run used an unsound
constraint** (referee report 6 K2, finding 1: the engine ordered the two kinds of ghosts, neighbours of the entrants
and departed originals, as if they were interchangeable). With the ordering restricted to ghosts of one kind the
case is still refuted at round 0: `logs/k2x_III15_name2.log` (184 s; the referee's private re-run agrees). III 15
is the only case that rested on a run with both kinds of ghosts.

| Pattern | Cases | Refuted | Left |
| --- | --- | --- | --- |
| I | 36 | 34 | I 4, I 8 |
| II | 73 | 70 | II 13; II 17 and II 62 with the activation in between after the second entry |
| III | 80 | 80 | — |
| all | 189 | 184 | **5** |

What killed the 15 that went: tie closure 5 (III 0, III 7, I 7, II 14, II 63); the facts of (b), (c) 1 (II 43);
departed originals and the last arrival's home 7 (I 5, I 6, II 4, II 7, II 8, II 9, II 10); all neighbours of the
entrants named 1 (III 15); the activation in between 1 (I 32), and it removes the order "before the second entry"
for II 17 and II 62.

Tried on I 4 without success: the K4 of the club that b joins as a fifth listed partition (`XB=1`): still a
consistent candidate after 28 rounds (440 s). All neighbours of the entrants named (`NAME=e`): consistent (680 s).

### The 5 cases left

| Case | Pattern | Arrivals at R | a goes to | b goes to |
| --- | --- | --- | --- | --- |
| I 4 | X sends e1, e2 | a itself (ping-pong) | X | part 1, a club that is not e3's |
| I 8 | X sends e1, e2 | one new vertex | part 1 | part 1, the club a joined |
| II 13 | X sends e1, e3 | one new vertex | part 1 | part 1, the club a joined |
| II 17 | X sends e1, e3 | two new vertices, the first after the second entry | part 0 | part 0, the club a joined |
| II 62 | X sends e1, e3 | two new vertices, the first after the second entry | part 1 | part 1, the club a joined |

In four of the five, a and b go to the same club. That club is not modelled at all yet: its K4 when a arrives and
its K4 when b arrives are actual partitions of the sequence, consecutive to the two triangles. In the fifth (I 4)
the club b joins is not modelled either. That is the next step, with the same tools.

### Caveats specific to this pass

* Three quick refutations were traced by hand to see that they are not artefacts: II 4 (departed originals: needs
  both "adjacent to an arrival" and "never moves again"), I 32 with the activation in between (the candidates are
  two 3-part clubs sending to each other, which Lemma 6(a) forbids, as in Lemma 9), III 15 (not traced).
* The departed-original constraint asks that these vertices be named. Three ghosts are enough: the repeated club
  needs at most one at its first moment, the other club at most two.
* The float self-test now reports a difference in *convergence* (CLEAN against "no verdict after 40 rounds") on one
  placement; verdicts never disagree.

## 9. Third pass (19 December, day): the last 5 cases

Everything in this section is **argued by one author and computed with one implementation; read by nobody**.

**Result: all 5 remaining cases are refuted, so all 189 club-local cases are.** With Proposition L9 and Theorem T′
this is the statement the chain to K6 was missing: a K2 club is not the first club to be exhausted. It rests on one
implementation, on the reduction to 189 cases (section 1), and on the splits into sub-cases made by hand in (h)–(j)
below. Nobody has read any of it.

**(f) Lemma 6(a), with its proof.** It decides most of what follows, so here it is in full.
*Let u be the uncoloured vertex of a partition (P_0, P_1, P3) of G − u into 3-colourable, 3-colourable, bipartite,
G not 8-colourable, and let T = {x1, x2, x3} be a K3 that is a whole component of a 3-part P_q in which u has at
most 4 neighbours. If u is adjacent to x1 and x2, it is adjacent to x3.*
Proof. Suppose not. Colour T by x1 → 1, x2 → 2, x3 → 3. u has at most two neighbours y, y′ in P_q outside T. If they
are in different components of P_q, colour each component so that y and y′ get colour 1. If they are in one
component, take any 3-colouring of it and rename its colours so that y and y′ get colours in {1, 2}. Then u can
take colour 3, and G is 8-colourable. ∎
No minimality is used. An uncoloured vertex has at most 4 neighbours in any 3-part other than its active part (it
has 3 in an active K4, or 2 in an active cycle, at least 3, 3, 2 in the three parts, and degree at most 9).

**(g) Virtual moves.** Let u be the uncoloured vertex of a Π-minimum partition (or of one of its views) with exactly
3 neighbours in a 3-part q that is not its active part. By Lemma 4 they are a K3 full component T joined to u. Put u
into q and take any v ∈ T out. No part changes size, and σ is unchanged (v had two neighbours in its part, u has two
there now). So the new partition is again size-maximum and σ-minimum, and every fact that depends on the partition alone holds in it with v uncoloured:
Lemma 4 for v, Lemma 6(a) for v, F6, no enlarging exchange, no σ-lowering exchange, tie closure, and a further
step of the same kind. It has the form of a move (u has usually moved already, so it is not a move of the once-only sequence; only
the partition matters). Until now the engine
looked only at exchanges through P3 and at the views of the active component.
In `hist.py`: `vm_violations`, `vm_lits`, depth `HIST_VM` (default 1).
Test (`vm_selftest.py`, depth 2): the 8 test graphs of `tie_selftest.py` that are not 8-colourable; on 1,787
size-maximum σ-minimum partitions no report, on 4,253 size-maximum partitions that are not σ-minimum a report every
time; 68,406 moves looked at (`logs/vm_selftest.log`). Lemma 6(a) after a move, and F6 after a tie, never fired in
the tests (dense graphs), so the tests do not exercise those two.
Also new in the engine: F6 in the other views of an active K4 (model) and after every tie exchange and virtual move
(`tie_fact`, kind `f6`); switches `F6v`, `F6t`. It has not decided any case.

**(h) The club that both exits join.** In I 8, II 13, II 17, II 62 the exits a and b go to the same 3-part. b is
adjacent to a, and b lands in a's part with exactly 3 neighbours there, so a is one of them: b joins the club C that
a joined. Its K4s are partitions of the sequence: KA = {a, c1, c2, c3} right after the first triangle (c1, unmoved,
leaves) and KB right after the second. C is active at KA, at KB, and at most once in between, because the fourth
activation of C would be a bad event before the third entry. So: variant i, KB = {b, a, c2, c3}; variant ii, one
arrival c4 in between, KM = {c4, a, c2, c3} (c2 leaves), KB = {b, a, c3, c4}. In `k2x.py`: `club=dict(var=...)`.

*Which listed roles can be c1, c2, c3.* A listed role is in C at KA only if it sits in C's part then and is somewhere
else at a later listed moment, so it leaves C in between. The entrant from C's part and the members of the sending
club S of that part are not in C: S = C would put a into S's K4, which is a different case of the 189 (`Sa`), and a
vertex does not change clubs inside one part. What remains:

| Case | C in | roles that can be in C | sub-cases run |
| --- | --- | --- | --- |
| I 8 | P_1 | w1 (the arrival at R at the second entry): c1 in variant i, c2 in variant ii, and then the second K4 follows at once | i; i, w1 = c1; ii; ii, w1 = c2 |
| II 13 | P_1 | w1 (arrives at R at the third entry): leaves C at KB or at a third activation of C | i; i, w1 = c2 (leaving at KB, and without fixing when); ii; ii, w1 = c3 |
| II 62 | P_1 | w1 (arrives after the second entry), w2 (at the third entry) | i; i with w1, with w2, with both (and without fixing when); ii; ii with w1 = c3; ii with w2 = c3 |
| II 17 | P_0 | members of S that arrive there before the second entry: c1 (variant i), c1 and c2 (variant ii) | i; i, s1 = c1; ii; ii with s1 = c1, s1 = c2, both |

A member of an original K3 that left a listed club earlier ("departed original", section 8(d)) may be a member of C:
the selection of section 8(d) already ranges over c1, c2, c3.

Every sub-case with a listed role in C and every sub-case of variant ii is refuted with the engine of section 8
(`logs/k2x_club_a.log`, `_b.log`, `_c.log`, and `logs/k2x_vm_II13g.log`, `logs/k2x_vm_II62g.log` for the versions
that do not fix when the role leaves C). What is left in each of the four cases is **variant i with no listed role
in C**.

**(j) Variant i, no listed role in C: is C active a third time?** Between KB and the third entry C is active at
most once (again the fourth activation would be an earlier bad event).
* *Not active* (`noc3`): one of c2, c3 is still in C at the third entry.
* *Active once* (`kc`): then KA was C's first activation, c1, c2, c3 are all unmoved at KA, c2 leaves at KB, and
  KC = {x, a, b, c3} is a partition of the sequence, x the arrival, c3 leaves. With an activation of R in between
  (II 17, II 62), KC comes before it (`pre`) or after it (`post`). Listed roles that can be x: in II 17 a member of
  S that leaves S after the second entry (`xid='s1'`); in II 62 the member g2 that leaves R after the second entry
  (`xid='g2'`); in I 8 and II 13 none (the listed vertices of C's part at the third entry are in S, or have been
  there since before the first entry).

All of these are refuted **at round 0** (facts only, no exchange and no catalogue): `logs/k2x_kc.log` (I 8: 2
sub-cases; II 17: 5), `logs/k2x_kc2.log` (II 13: 2; II 62: 4). With 6a switched off each of them is satisfiable,
except II 62 with x = g2, which needs any one of several facts.

*By hand, for C in the 3-part that e1 did not come from (I 8, II 13, II 62).* Let e1 come from P_0 and C lie in P_1.
(1) At the K4 that sends e1, its neighbours are its 3 mates in P_0, a and b in P3, and exactly 4 vertices of P_1
(S3F fails, degree at most 9). So every neighbour of e1 other than a, b is a mate or is in P_1 at that moment.
(2) {a, b, c1, c2, c3} is a K5: b is adjacent to c2, c3 (KB), and C is a K3 component at the first triangle, where
b may be taken as the uncoloured vertex; Lemma 6(a). (3) At the third triangle, with e1 uncoloured, a and b lie in a
K3 component {a, b, z} of P_1; Lemma 6(a): e1 is adjacent to z. (4) *Not active:* z is c2 or c3. At the second
triangle {a, c2, c3} is a K3 component and e1 is adjacent to a and z, so to c2 and c3; at e1's own K4 {c1, c2, c3}
is a K3 component, so e1 is adjacent to c1: {a, b, c1, c2, c3, e1} is a K6. (5) *Active once:* z = x, and x was not
in P_1 before it arrived, so by (1) x is a mate of e1. In I 8 the mates never move again (corollary D4), in II 13
they stay until the third entry; in II 62 the mate g2 may be x, and that sub-case is refuted by the computation only.
*For C in e1's own part (II 17)* step (4) is immediate from (1) (z would be a neighbour of e1 in P_0 that is not a
mate), but in step (5) x may come from P_1; the computation refutes it (needs 6a and "joined to the K3"). A hand
proof, written after the referee's partial derivation (argued by the author, **read by nobody**); the mates of e1
are e3, g1, g2, and g2 leaves R only after the second entry:
(i) x ~ a, b (the K4 of C's third activation) and e1 ~ x (Lemma 6(a) at the third triangle), so by (1) x is in P_1
at the first entry, and the nine neighbours of e1 are e3, g1, g2, a, b, e2, x, n1, n2 with e2, x, n1, n2 in P_1.
(ii) At the second triangle, e1 uncoloured: e2, b are its P3-neighbours and e3, g1, g2, a its P_0-neighbours, so
x, n1, n2 are all still in P_1, exactly three: a K3 full component (Lemma 4).
(iii) At the third triangle, e1 uncoloured: P3 holds e2, e3; P_0 holds g1, a, b, x; so g2, n1, n2 are in P_1,
exactly three: again a K3 full component. So g2 has joined the club of n1, n2 and x has left it.
(iv) If x was pushed out by an arrival other than g2, that arrival stays, and when g2 arrives later n1 or n2 must
leave, against (iii). So g2 pushes x out: the order "KC before the activation in between" is impossible, and in the
other order the K4 {g2, x, n1, n2} comes right after that activation.
(v) b ~ n1, n2. The neighbours of b are a, e1, e2, c1, c2, c3, x and two more, β1, β2, all four of c1, x, β1, β2 in
P_1 at the second triangle. With b uncoloured there, three of them lie in one component (Lemma 5(a), component
form): either {x, β1, β2} = {x, n1, n2}, or c1, β1, β2 are the club D′ that c1 joined; in the second case, at the
first triangle b has the P_1-neighbours e2, x and two members of the K3 component D, no three in one component.
(vi) At KC, b uncoloured: {g2, n1, n2} is a K3 full component of P_1 and b is adjacent to n1, n2, so to g2
(Lemma 6(a)); but g2 is not among the nine neighbours of b. ∎
The computation refutes this sub-case with nothing but: the active component is full, Lemma 4, "joined to the K3",
Lemma 6(a), the listed parts and one move per vertex (referee report 6 K2, finding 4).

So in all four cases the decisive sub-case has a hand proof (the sub-case x = g2 of II 62 excepted), and the
computation agrees with it.

**(i) Other things built in this pass.** *Where c1 goes:* in variant i with no role in C, "c1 enters P3" is refuted
at round 0 in I 8 and II 17, so c1 moves by S3F to a club D of the other 3-part, and KD = {c1, q1, q2, q3} is the
partition right after KA (`kd=True`, `qids`). In I 8 the sub-cases with a member of S among q1, q2, q3 are refuted;
the one without is still consistent after 2,171 s (`logs/k2x_kd_I8.log`). The II 17 run was stopped after 70
minutes without a verdict. Not needed after (j).

### Result

| Case | Result | By |
| --- | --- | --- |
| I 4 | **refuted** | virtual moves alone, no new partition (`logs/k2x_vm_I4.log`, 19 rounds, 146 s) |
| II 13 | **refuted** | 5 sub-cases of (h); "variant i, no role in C" twice: with virtual moves (`logs/k2x_vm_II13.log`, 350 s) and by (j) at round 0 |
| II 62 | **refuted** | 9 sub-cases of (h); "variant i, no role in C" twice: with virtual moves (`logs/k2x_vm_II62.log`, 72 s) and by (j) at round 0 |
| I 8 | **refuted** | 4 sub-cases of (h); "variant i, no role in C" by (j) at round 0. (Without (j) it stays consistent: virtual moves and F6, 915 s; with KD, 2,171 s.) |
| II 17 | **refuted** | 6 sub-cases of (h); "variant i, no role in C" by (j) at round 0, 5 sub-cases. (Without (j) it stays consistent: virtual moves at depth 2, 670 s; with F6, 342 s.) |

| Pattern | Cases | Refuted | Left |
| --- | --- | --- | --- |
| I | 36 | 36 | — |
| II | 73 | 73 | — |
| III | 80 | 80 | — |
| all | 189 | **189** | **0** |

Negative results of this pass: tie closure at depth 3 leaves II 13 "variant i" consistent (81 s); virtual moves at
depth 2 leave II 17 consistent; KD leaves I 8 consistent. What decided I 8 and II 17 was a partition that had not
been listed (the third activation of C), not a deeper search.

### What this is and is not

* It is a computation with one implementation plus case splits by hand. "Refuted" means: the constraint model of
  that case, or of each of its listed sub-cases, has no solution (`INFEASIBLE` from CP-SAT), possibly after cuts
  from exchanges and the catalogue.
* The splits of (h) and (j) are argued in this section only. A coincidence of roles that is possible and not listed
  would be a hole that no computation shows. The same holds for the 189 cases of section 1.
* Inputs taken from elsewhere, all argued and unread: Proposition L9 and corollary D4, the start convention,
  Lemma λ, departed originals, the order of bad events ("first bad event").
* Refutations at round 0 that were looked at: II 13 and II 62 with w1 in C (need 6a at several moments); the
  sub-cases of (j) (6a; II 17 also "joined to the K3"; none needs the constraints written for KC itself, the listed
  K4 {x, a, b, c3} is enough); II 62 with x = g2 (each generic fact can be dropped singly); II 17 with x from S
  (needs 6a or "joined to the K3"). With all generic facts off every one of them is satisfiable
  (`logs/k2x_kc_trace.log`).
* Engine self-tests after today's changes: `logs/vm_selftest.log`, `logs/tie_selftest2.log`,
  `logs/float_selftest2.log` (0 disagreements), `logs/hist_selftest2.log` (no false report).
* All 33 sub-cases of (h) and (j) other than the four "variant i, no listed role in C" runs were re-run with the
  final code in one go: 33 of 33 refuted (`logs/k2x_final3.log`).
* The 189 cases were re-run as a whole with the corrected engine: §11.
* (Superseded:) at the time of §9 the 189 cases had not been re-run as a whole. The 184 earlier refutations do not use
  virtual moves and stand as they were; more facts can only refute more.

## 10. Referee report (agent, 2026-12-19; `../agents/referee/REPORT6_K2.md`)

An agent that had not seen the work read this note, the audit, `k2x.py`, `k2x_club.py` and the model half of
`hist.py` line by line, with the brief to find a missing case or a constraint stronger than the mathematics.
Verdict: no error; it could not break the reduction to 189 cases (counts 36/73/80 reproduced; D4 and Lemma λ
re-derived), the splits of §9(h) and §9(j) (tables complete, also for the arrivals c4 and x, which the text covers
only partly), Lemma 6(a) and where it is applied, the hand proof of §9(j), or the virtual-move argument.

* One unsound constraint found (ghost ordering across kinds). It affected only III 15; fixed in `hist.py`, III 15
  re-run and still refuted (§8 above).
* One latent over-constraint (the partition KM copies fixed parts of the first moment): not triggered by any run;
  `k2x.py` now asserts the condition under which it is sound.
* The hand proof of §9(j) also disposes of variant ii in I 8, II 13, II 62 (the third vertex of C at the third
  triangle is then c4, which would have to be a mate of e1).
* Wording of §9(h): "a listed role is in C only if it is somewhere else later" holds here because every listed role
  is a member of R or S at a listed moment and R, S ≠ C; as a general statement it would not be justified.

**Not audited by anyone but the author:** how exchange, tie and catalogue cuts are turned into clauses
(`nogood_lits`, `sigma_violations`, `tf_lits`, `vm_lits` in `hist.py`). I 4 and the 31 base cases that are not
refuted at round 0 depend on it; 151 of the 182 base refutations of `logs/k2x_final2.log`, and all sub-cases of
§9(j), are at round 0 and do not. Status stays "computed, case splits argued; read by one agent, by no person".

## 11. The clauses were unsound in four places; corrected engine, full re-run (19 December, evening)

**Referee report 7** (`../agents/referee/REPORT7_NOGOODS.md`) audited what nobody but the author had read: how a
violation found in a witness is turned into a clause. It built a differential test (true partitions of graphs that
are not 8-colourable; a witness is a true configuration after 1–4 random changes; every clause derived from the
witness must hold on the true configuration) and found **four unsound constructions**, each shown on a real graph:

| | What was wrong | Could affect |
| --- | --- | --- |
| A, A′ | a ghost or a pool vertex taken into P3 was not required to exist, so the clause asserted "this vertex exists" | every run with exchange clauses and ghosts or pool vertices |
| B | two hidden floats taken out of P3 into the same 3-part: the edge between them was not in the clause | runs with floats |
| C | after a tie exchange, the non-edges inside P3 of the new partition were treated as constants | runs with tie closure (§8(a)) |
| D | a cache key without the moment (found by reading) | only `HIST_VM=2` and above |

The author reproduced it: with the engine as it was, 3,979 of 18,756 clauses are falsified by a true configuration;
with the corrected engine, 0 of 43,183, and 0 of 89,409 in two later runs (`clause_selftest/`,
`logs/clause_selftest.log`). All five are fixed in `hist.py` (the same omission A′ in the older `twinall/xch.py`
too). The fix is tested, not proved. The other self-tests are unchanged (`logs/tie_selftest3.log`,
`logs/vm_selftest2.log`, `logs/float_selftest3.log`).

**Full re-run with the corrected engine** (`k2x_final4.sh`; this engine also has the ghost fix of §10, F6 in every
view and virtual moves):

| What | Result | Log |
| --- | --- | --- |
| base model, all cases except the seven below (33 + 70 + 79 = 182) | 182 of 182 refuted | `logs/k2x_final4_I.json`, `_II.json`, `_III.json` |
| I 4 (virtual moves) | refuted, 110 s | `logs/k2x_final4_A.log` |
| I 32, II 17, II 62 with the activation in between before the second entry (`MID=1`) | refuted | `_A.log`, `_B.log` |
| III 15 with all neighbours of the entrants named | refuted at round 0, 165 s | `_A.log` |
| I 8: 3 sub-cases of §9(h), 2 of §9(j) | all refuted | `_A.log` |
| II 13: 5 sub-cases of §9(h) (the first by virtual moves, 252 s), 2 of §9(j) | all refuted | `_B.log` |
| II 62: 9 sub-cases of §9(h), 4 of §9(j) | all refuted | `_B.log` |
| II 17: 5 sub-cases of §9(h), 5 of §9(j) | all refuted | `_B.log` |

So **189 of 189**, now in one run with one engine. Note that with virtual moves in the engine the base model alone
refutes 182 cases (it was 137 at round 0 and 32 after cuts in the first pass); how many of these now need a cut was
not counted.

What the referees have and have not covered, together: the reduction to 189 cases and the splits (report 6 K2);
the hand inputs (report 6 L9); the model half of the engine (report 6 K2); the clause half (report 7, by test and
by reading). Not covered by anyone: the catalogue of reducible configurations and its matcher (taken as given by
report 7); a second implementation; anything with more than one moment in the clause test; and no person has read
any of it.

## 12. Second implementation, the case list compared, and what carries the refutations (19–20 December)

**(a) Second implementation** (`../agents/implementer/`, report `REPORT.md`). An agent that was given the
documents and not the code wrote its own case enumeration and its own CP-SAT model (unnamed neighbours as counts
per trajectory instead of floats; no catalogue; no CEGAR on exchanges). Result in its model: **all cases
refuted**, 191 of its 206 by the static facts with ω ≤ 5 imposed up front (each in under 3 s), 11 more after
naming the later members of the clubs that a and b join and the departed originals, the last 4 with virtual
moves. The 15 cases its facts leave open are 14 of the 20 that §4 lists after the first pass, plus one.
It was not blind (it had read this note, numbers included), nobody has read its model, and an unsound line would
also show up as "everything refuted". Its ablations say Lemma λ, the exchange fact and (at stage 2) the
exclusion constraints are needed by no refutation; three ablation runs were not finished. Its two-entry control
is infeasible in all 14 pattern-I cases tried. It gives hand arguments for its four last cases (appendices A, A′)
and notes that "a to P_0 but not into R" (pattern I) and "b to P_1 but not into R" (pattern III) are empty by
Binding, 9 and 38 of its cases; they are in the list of §1 and harmless.

**(b) The case lists agree.** The agent counted 82 cases in pattern III (97 if g1 is by definition the arrival
at m1) against 80 here. Compared by program on 20 December (`ablate/compare_lists.py`,
`ablate/out/compare_lists.log`): every one of the agent's 191 cases (its convention B) is a case of `instances()`; this list
does not order the two arrivals w1, w2 (the model is symmetric in them unless `mid` is set), which merges some of
the agent's cases; and it contains 17 cases the agent's enumeration excludes (three members of S that all move,
and similar), which are harmless. **No case is missing.** The comparison was made by the author of this list.

**(c) What carries the refutations** (`ablate/`; engine of §11, default switches, `ROUNDS=0` = facts only).

| | I | II | III | all |
| --- | --- | --- | --- | --- |
| cases | 36 | 73 | 80 | 189 |
| refuted by the facts alone (no K6 clause, no catalogue, no exchange) | 27 | 56 | 68 | 151 |
| … with Lemma 6(a) switched off | 24 | 40 | 65 | 129 |
| … with Lemma 4 for components (`L4c`) switched off | 26 | 49 | 66 | 141 |
| of the rest: refuted with K6 cuts only (no exchange cut, no catalogue) | 5 | 11 | 11 | 27 |
| of the rest: refuted with K6 and catalogue cuts (no exchange cut) | 1 | 3 | 0 | 4 |
| need exchange cuts or virtual moves | 3 | 3 | 1 | **7** |

The seven are I 4, I 8, I 32, II 13, II 17, II 62, III 15. Switching off 5(a), F6, C1 or S changes at most one
case at round 0. "No exchange cut" = `ablate/noexch.py`, which disables the three violation searches of the
CEGAR loop and keeps the facts, the hidden-bipartite check, K6 and the catalogue.

So the K2 lemma is, for 178 of the 189 cases, Lemma 4, Lemma 6(a), the counts 3 + 4 + 2 and ω ≤ 5; the
catalogue matters for 4 cases here and for none in the second implementation.

**(d) By hand.** `docs/archive/K2_HAND.md` (argued by the author in one day, read by nobody): a hand argument for
every case. The reduction: two of the three entrants are K4-mates sent by one club R. Lemma S: if the K4 that
sends the second mate has another member that never moved, the K2 component it enters is joined to that K4 (K6);
no exits, coincidences or patterns. Otherwise R is at its third activation, and the three patterns are done by
the ledger of a vertex that sits in three triangles, each case ending in an explicit K6 or a count
contradiction. If that note is right, this computation is a check of it and no longer an input to the K6 claim.
