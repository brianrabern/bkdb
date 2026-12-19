# K2 clubs with long cycles allowed: a club-local recomputation (2026-12-18, night)

Status: **computed with one implementation (`k2x.py` on `hist.py`), read by nobody**; the reduction to cases in §1
is argued. This does not prove the K2-club lemma: 20 cases are left. "CLEAN" means a candidate structure that
satisfies every encoded fact; it is not a graph.

Why: `docs/K2_CLUB_LEMMA9P.md` proves that no K2 club of P3 is exhausted only if every active component of P3 is a
triangle, and its code is lost. Path clubs are now handled separately (`CANONICAL.md`, Theorem T′), so long cycles
are present and the K2 statement has to hold with them. This note redoes the club-local part from nothing, in the
history engine, without any assumption on the rest of P3.

## 1. The cases (argued)

Z = {a, b} is a K2 component of P3. e1 enters, a leaves, e2 enters, b leaves, e3 enters and the triangle
e1 e2 e3 has no unmoved vertex. Take e1 from part 0.

* **Mates.** If two of the entrants come from the same 3-part, the later one was unmoved in that part when the
  earlier one entered, and is adjacent to it; the earlier one's neighbours in that part were its three K4-mates.
  So they are K4-mates, sent by the same club. Three entrants, two parts: the origin parts are 001, 010 or 011
  (patterns I, II, III); 000 is one club sending three times, a K6 (`docs/LEMMA9_AUDIT.md`, corollary).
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
* in pattern I the members of R at moment 2 never move again (corollary D4 of `docs/LEMMA9_AUDIT.md`);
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
