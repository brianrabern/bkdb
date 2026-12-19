# K2 clubs with long cycles allowed: a club-local recomputation (2026-12-18, night)

Status: **computed with one implementation (`k2x.py` on `hist.py`), read by nobody**; the reduction to cases in §1
is argued. This does not prove the K2-club lemma: after the second pass (§8) **5 of the 189 cases are left**
(20 after the first pass, §3). "CLEAN" means a candidate structure that satisfies every encoded fact; it is not a
graph.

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

## 8. Second pass (night of 18–19 December): from 20 cases to 5

Everything in this section is **argued by one author and computed with one implementation; read by nobody**.
Five new ingredients, each a statement that holds for every Π-minimum partition or every rule-following sequence.

**(a) Tie closure.** An admissible exchange that keeps |S3| and keeps σ leads to a partition that is again
size-maximum and σ-minimum. So everything holds there too: Lemma 4 for its uncoloured vertex (with exactly 3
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
other departed ones and to at least one arrival. It is not in P3 (it would be a P3-neighbour of the entrant, and
those are the two vertices of the component). So it sits in the other 3-part, in a full club, and never moves
again. In the model: up to three "ghost" vertices (named vertices that may be absent), and a choice, for each
club, of which named vertices these are. Also: the last arrival at a sending K4 still has its previous home, so it
has exactly 3 neighbours in the other 3-part or exactly 2 in P3.

**(e) The activation in between (j = 2).** The K4 {w1, e′, g1, g2} from which g2 leaves is a fourth listed
partition (`MID=1` after the first entry, `MID=2` after the second): g2 moves by S3F, or enters P3 if S3F fails for
g2 and e′.

Also built, used only to explore: ghosts for *all* neighbours of the entrants (`NAME=e`), which refutes case
III 15 on its own but is slow.

### Result

`logs/k2x_tie.log` (the 20 with (a) alone), `logs/k2x_do.log` (the 14 then left, with (b)–(d)), `logs/k2x_final2.log`, `logs/k2x_final2.json` (all 189 with (a)–(d): 182 refuted, 7 consistent), `logs/k2x_mid.log` ((e) on
the three j = 2 cases among the 7), `logs/k2x_III15_name.log` (case III 15 with all neighbours of the entrants named).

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
