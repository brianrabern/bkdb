# Referee report 6: "a K2 club is not the first club to be exhausted" (2026-12-19)

Scope: `research/swap/hist/K2X.md` §1–2, 8, 9; `k2x.py` (`instances`, `build`); `k2x_club.py`; the parts of
`hist.py` they use; `docs/archive/LEMMA9_AUDIT.md`; `docs/archive/K2_CLUB_LEMMA9P.md` §3–4. No repository file was changed. Scratch
scripts and a patched copy of the engine are in `/tmp/ref6/` (outside the repository).

**Bottom line.** I found no missing case in the reduction to 189 cases, none in the splits of §9(h) and §9(j), and no
part fixed at a moment where the vertex could already have moved, in the configurations that were actually run. I
found one constraint in the engine that is stronger than the mathematics. It affects exactly one recorded refutation
(III 15). With the constraint corrected in a private copy, III 15 is still infeasible. Everything else below is a note.

---

## 1. GAP: the recorded refutation of III 15 used an unsound symmetry-breaking constraint

* Where: `hist.py` lines 100–105 (`Hist.__init__`); `k2x.py` line 123; run recorded in `k2x_record.sh` line 5,
  `logs/k2x_III15_name.log`; K2X.md §8 "all neighbours of the entrants named 1 (III 15)".
* Claimed: "ghosts are interchangeable: order them by their neighbours among the roles".
* Why it is wrong. With `NAME=e` and the default `DO=1`, the ghost list is x0…x9 (neighbours of entrants) followed
  by o1, o2, o3 (departed originals). The two kinds are not interchangeable: only o-ghosts can be selected as departed
  originals (`cands = others + dog`), and a present o-ghost must be selected. The code nevertheless imposes, across
  the boundary, `present[o1] → present[x9] → … → present[x0]` and `key(x9) ≥ key(o1)`. So in every branch where a
  departed original is not a listed role, all ten x-ghosts must exist and each must have an adjacency key at least
  that of o1 (which is adjacent to the entrant, to unmoved members and to an arrival). Nothing in the mathematics
  gives that. Branches with a departed original could have been refuted for this reason alone.
* Scope. Only runs with `NAME` set. Without `NAME` the ghosts are o1, o2, o3 only, and those are interchangeable.
  III 15 is the only case whose refutation rests on a `NAME` run (it was CLEAN in `logs/k2x_final2.log`).
* Check I ran. Private copy of `hist.py` with the present-chain and the key ordering applied only between ghosts of
  the same kind, `k2x.py` unchanged: `PAT=III ONLY=15 ROUNDS=40 TL=200 NAME=e` → `round 0 INFEASIBLE`, 183 s. So the
  verdict stands. With the current engine and no `NAME`, III 15 gave no verdict in 285 s.
* Fix: restrict both loops to consecutive ghosts of one kind, re-run III 15, replace the log. I also checked the
  count "10 ghosts are enough" for pattern III: at most 2 + 4 + 4 non-role neighbours. Correct.

## 2. NOTE: `KM` inherits fixed parts from the first moment (latent over-constraint, not triggered)

* Where: `k2x.py` line 177, `pm = dict(pa)`.
* `pa` is copied from the partition K1, so the members of E[1] (e′, g1, g2) are fixed in R's part at KM. KM is not
  consecutive to KA. This is sound only because, in every sub-case run, R is not active between the first and second
  entry (j = 1, or j = 2 with `mid=2`). With `mid=1`, or in pattern III (E[1] = S), it would be the same kind of bug
  as the one fixed at KC. Suggested: `assert mid != 1 and pat != 'III'` when `var == 'ii'`, or set those roles to '?'.
* The other dictionaries I checked one by one and found sound: `part` (K_t), `pa` (KA, consecutive to T1), `pb`
  (KB, consecutive to T2), `pc` (KC: members of S free after today's fix; in pattern I the fixed members of R2 are
  justified by D4), `pd` (KD, consecutive), the `Kd` dictionary for `mid=1` and `mid=2`, the `post` copy `pp`.

## 3. NOTE: §9(h), the criterion for listed roles in C is loosely worded; the table is right

* Claimed: "A listed role is in C at KA only if it … is somewhere else at a later listed moment".
* As a general statement this is not justified (a role could sit in C and stay). It holds here because every listed
  role is a member of R or S at a listed moment and R, S ≠ C in these cases; so a role in C must leave C or have come
  from C. I re-derived the table for all four cases, including what the text does not state:
  * the arrival c4 of variant ii can be no listed role in any of the four cases (it enters C's part between the
    first and second entry; no listed role does that, given `mid=2`); in II 17 it may be a departed original of S,
    which the selection of §8(d) allows (c4 is in `others`);
  * x (arrival at KC): none in I 8 and II 13, g2 in II 62, a member of S in II 17. Agrees with the text;
  * where c1, c2, c3 go when they leave: every landing in R or S is one of the listed `ids` sub-cases or is excluded
    by timing (`mid=2`) or by D4.
* "S = C is a different case": it is `Sa` (and `Sb`) in pattern I, `Sa` in pattern II, w = a for II 17. All are in
  `instances` and are INFEASIBLE in `logs/k2x_final2.json`. The base model of a case with `Sa` false does exclude
  a ∈ S (the K4 is a full component), so the split is a true partition.
* "At most one activation of C in between" and "at most one between KB and the third entry": correct. KB has at
  most 3 moved members, and KC would be the third activation, which forces KA to be the first.

## 4. NOTE: §9(j), II 17 "active once" has no hand proof; what I could confirm

* The hand proof (1)–(5) for C in the part e1 did not come from is correct. I checked each use of Lemma 6(a): the
  component is a K3 full component at that partition, and e1 (or b) has at most 4 neighbours in that part. The same
  argument also disposes of variant ii in I 8, II 13, II 62: at T3 the third vertex of C is c4, e1 ~ c4 by 6(a),
  c4 was not in P_1 at K1, so c4 is a mate of e1 that left R before the second entry, impossible with `mid=2`.
* II 17, step (5), is computation only. By hand I get, from e1's views at T2 and T3 and degree 9: e1's three
  P_1-neighbours at T2 are a K3 component {x, n1, n2}; at T3 they are {g2, n1, n2}; so g2 is the arrival that pushes
  x out and KC follows the in-between activation (the order `pre` is impossible). The outline in K2X.md says c2 must
  be that arrival. I could derive that only in one branch (b joined to {x, n1, n2}, via Lemma 5(a) at KC). I did not
  complete the other branch.
* What the computation needs: `II17C` sub-case `kc='post'` is INFEASIBLE with `HIST_OFF=F6,S,C1,5a`, `DO=0 GF=0
  LAM=0 LINK=0` and all `K2X_KCOFF` switches off; it becomes SAT if `L4c` or `6a` is also switched off. So it rests
  on: active component full, Lemma 4, "joined to the K3", Lemma 6(a), the listed parts, one move per vertex. I found
  each of these sound.

## 5. NOTE: reduction to 189 cases (§1 against `instances`): no hole found

Checked by constructing histories and asking whether they fall in a listed case:
* two entrants from one part are K4-mates (the later one is unmoved, adjacent, in the same part at the earlier
  entry): correct; 000 needs a third activation of R after two sends into Z, excluded by D4;
* j ≥ 1 always; j ≤ 2; for j = 2 the K4 at m2 has exactly 3 moved members, so g1 is moved, g2 unmoved and m1 is
  the first activation: correct;
* a or b as arrival at R, as member of R at m1 (pattern III only), as member of S; a member of S later in R (g or
  w); g2 later in S; departed originals of one club sitting in the other (through the §8(d) selection): all present;
* a joining S after S has sent (pattern III), b joining S after the second entry (pattern II): not listed
  coincidences and not needed, because a (b) is then in no listed K4; the model does not exclude them;
* `instances` contains vacuous cases (pattern II, j = 1, w = a; `II62` variant ii with w2 = c3). Harmless.
* Counts 36, 73, 80 reproduced.

## 6. NOTE: inputs I re-derived

* D4 (K6 at the next activation of a club that sent e1 and e2): follows from 6-S(b) of `K2_CLUB_LEMMA9P.md` §4.2,
  whose two-step proof I read and found correct. D4 is used both to fix R2 at the third moment and to drop
  coincidences in pattern I.
* Lemma λ: correct (each change of P3 adds a degree-9 vertex and removes one cycle vertex; every partition of the
  sequence is Π-minimum).
* Departed originals and "the last arrival's home": correct, including for the first uncoloured vertex of the
  sequence (profiles (3,3,2), (3,3,3), (3,4,2) all satisfy the disjunction).
* Refutation of II 17 with the in-between activation before the second entry (round 0, 2.7 s): confirmed by hand.
  6(a) at T2 gives e1 ~ w1; at T3, e1 has a, b, g1, w1 in P_0 and 6(a) on C forces a fifth neighbour there.

## 7. NOTE: Lemma 6(a) (§9(f)) and virtual moves (§9(g))

* The proof of 6(a) is correct. The hypothesis "at most 4 neighbours in that part" holds wherever the engine uses
  it: every view of an active K4 (3 in the active part, at least 2 in P3), every view of an active triangle, and
  the new uncoloured vertex after a virtual move (it has 3 in its new active part). Tie partitions do not use 6(a).
* Virtual move: the new partition is valid (u has 2 neighbours left in the part), |P3| is unchanged and σ is
  unchanged (v had exactly 2 neighbours in its part by Lemma 4). Only static facts are applied to it. I read
  `vm_moves`, `vm_view`, `six_a`, `vm_violations`, `vm_lits` and the `tf_lits` branches line by line: sound.
* `research/club-k6-lean/lemma6a_z3.py` run: ALL AS EXPECTED. `research/club-k6-lean/BK/Lemma6a.lean` not compiled (no toolchain); its statement
  `lemma_6a` matches the fact used, with a slightly different recolouring (one colour swap outside the triangle).

## 8. NOTE: what the verdicts rest on that I did not audit fully

* I 4 (re-run today: INFEASIBLE, round 18, 132 s), II 62 with `mid=1`, `I8` variant i with w1 = c1, and the 31 base
  cases not refuted at round 0 in `logs/k2x_final2.log` depend on the exchange, tie and catalogue nogoods. I audited the virtual-move path
  only; the literal construction in `nogood_lits` and `sigma_violations` I skimmed.
* "More facts can only refute more": I checked with `git diff` (38ba352 → 260b567 → HEAD) that no constraint of
  `build` or of the engine was removed or weakened between the passes; removed lines are refactoring.
* Re-runs that agree with the logs: `II17C` sub-cases 0 and 2, `II17` and `I32` with `MID=1` at round 0; II 17
  `MID=2` base is SAT at round 0; `II17C` sub-case 0 and `I8C` sub-case 1 are SAT with `HIST_OFF=6a`.

---

## What I read

* Line by line: K2X.md (all); LEMMA9_AUDIT.md (all); `k2x.py` (all); `k2x_club.py` (all); `hist.py` lines 1–430
  (model, `traj`, `state`, `c1_facts`, `views`, `active_facts`) and 589–641, 721–760 (virtual moves, `tie_fact`,
  `dexp`); K2_CLUB_LEMMA9P.md §3–§4; `research/club-k6-lean/lemma6a_z3.py`; `research/club-k6-lean/BK/Lemma6a.lean` statements and the final theorem.
* Skimmed: `hist.py` 430–588 and 642–720 (`view_violations`, `nogood_lits`, `sigma_violations`), `run`;
  CANONICAL.md §3 (Lemma G only); earlier referee reports (headers only); logs named above.
* Not read: `/tmp/cr/cr.txt`, `docs/archive/K6_REDUCTION.md`, K2_CLUB_LEMMA9P.md §5–7, `twinall.py` and the catalogue,
  `xch.py`, the self-test scripts, Theorem T′.

## Verdict

A (189 cases): not broken; I tried every coincidence and ordering I could construct between a, b, the entrants,
R at both moments, S, departed originals and the two exits, and each one is a listed case or is excluded by a
stated rule. B (splits of 9(h), 9(j)): not broken; the tables are complete, including c4 and x which the text
covers only partly. C (over-constraints): one found (ghost ordering under `NAME`, finding 1), harmless for the
verdict after correction; one latent (KM, finding 2), not triggered. D (Lemma 6(a)): correct, hypothesis always
met. E (hand proof of 9(j), virtual moves): correct; the II 17 "active once" sub-case remains computation only,
resting on four facts I found sound. Not covered by this report: the soundness of the exchange, tie and catalogue
nogoods, on which I 4 and 31 further base cases depend (`logs/k2x_final2.log`: 151 of the 182 refutations are at
round 0, 31 come after cuts).
