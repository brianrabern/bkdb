# Canonical exit: the vertex next to the entrant leaves (2026-12-18, evening)

Status of everything here: **argued by one author (Claude), read by nobody**, plus computations with one
implementation (`hist.py`). Nothing is proved. Negative results are in §6.

Setting as in `../SIZE_FIRST.md`: size-first potential Π (|S3| maximum, then σ minimum), parts P_0, P_1
(3-colourable) and P3 = S3 (bipartite), rule S3F (P3 is entered from an active K4 only if no unmoved member has
exactly 3 neighbours in the other 3-part), every vertex moves once.

## 1. Two facts that hold for any rules

**Named neighbourhood.** Let ε enter P3 from the active K4 E ⊂ P_a, landing between the ends o, o′ of a path
component of P3. S3F fails at E and ε is unmoved, so ε has 3 neighbours in P_a, at least 4 in P_b, 2 in P3: degree
9 and

  N(ε) = (E − ε) ∪ {o, o′} ∪ N_b(ε),  |N_b(ε)| = 4.

Every unmoved member m of E has the same profile (3, 4, 2), and its two P3-neighbours are the two ends of one path
component of P3 at that moment (m may be taken as the uncoloured vertex; a vertex placed where it has exactly r
neighbours closes an odd cycle that is a full component).

**Parity Lemma (mate edge).** Let F be an active cycle all of whose vertices are entrants (an exhausted club; a
triangle is allowed). Then F has two consecutive vertices ε, m, with ε the earlier entrant, such that m was an
unmoved member of E_ε, the K4 that ε left.

*Proof.* Let ε, ε′ be consecutive on F, ε earlier. ε′ is adjacent to ε, is unmoved when ε enters and is not in P3
then, so ε′ ∈ (E_ε − ε) ∪ N_b(ε): either ε′ is an unmoved mate of ε, or ε′ came from the other 3-part. If no edge
of F were a mate edge, origin parts would alternate round the odd cycle F. ∎

For a mate edge (ε, m): m entered between ε and the other end o of a leftover, with exactly those two
P3-neighbours, while at ε's entry its P3-neighbours were the ends b1, b2 of a path component. Hence **if o was in P3
at ε's entry, o was an end of its path component then**; and b1, b2 (unless equal to o) have left P3 in between.

## 2. The rule

**Canonical exit.** From an active odd cycle of length ≥ 5 whose latest entrant is ε, an unmoved cycle-neighbour of
ε leaves.

A fresh path club c_1 … c_L (L ≥ 4 even) entered by e = x_0 then has one possible history up to the choice of the
end: c_1 leaves, x_1 refills, c_2 leaves, x_2 refills, …; x_j takes the place of c_j, and the cycle
(e, x_1, …, x_{j−1}, c_j, …, c_L) always has exactly one unmoved neighbour of the latest entrant until c_L has left.

**Lemma R (refill neighbour).** Under S3F and canonical exit, for 1 ≤ j ≤ L:
(a) x_j is adjacent to x_{j−1} and, for j < L, to c_{j+1}; x_L is adjacent to x_{L−1} and e;
(b) x_j is not a mate of x_{j−1}; so x_j ∈ N_b(x_{j−1}), one of four named vertices, and the origin parts of
    e, x_1, x_2, … alternate;
(c) x_L, the entrant that would exhaust the club, is an unmoved member of E, the K4 that e left.

*Proof.* (a) The leftover of c_j has ends x_{j−1} and c_{j+1} (or e). (b) The other end (c_{j+1}, or e when j = L)
was in P3 when x_{j−1} entered, and was an internal vertex of the path x_{j−1} entered (that path has at least 4
vertices; for j = 1 it is the fresh club and c_2 is internal; for j = L it is c_L e x_1 … x_{L−2} and e is
internal). By §1 an unmoved mate of x_{j−1} is adjacent to no internal vertex. (c) x_L has the origin part of e
(L is even), is adjacent to e and was unmoved in that part when e entered; the only such neighbours of e are its
K4 mates. ∎

So exhaustion of a path club needs a mate n of its first entrant to come back and close the cycle, after both of n's
original P3-neighbours b1, b2 have left P3.

## 3. Lemma S for a waiting neighbour

**Lemma G.** Let D be active, |D| ≥ 5, e ∈ D, a ∈ D not adjacent to e, n ∈ P_0 adjacent to e with exactly two
neighbours in P_0. If e has at most 3 neighbours in P_0, then n has at least 2 neighbours in P3 − {e, a}.

*Proof.* Take a uncoloured. If n had at most one neighbour in P3 − e, then (P_0 − n) + e and (P3 − e) + n would
be admissible (e has at most 2 neighbours in P_0 − n), with the same sizes, and σ would change by
(d_0(e) − 1) + |N(n) ∩ (P3 − e)| − 2 − 2 ≤ −1. ∎  (This is the two-swap Lemma S of `../SAFE_SLOT.md` in one position.)

If e has 4 neighbours in P_0 and (P_0 − n) + e is still 3-colourable, the same count gives only: n has at least one
neighbour in P3 − {e, a}.

**Consequence for the returning mate n of §2.** While a cycle through e is active, the P3-neighbours of n lie in
{b1, b2, e, x_{L−1}}. Apply Lemma G on the last cycle (x_{L−1}, c_L, e, x_1, …) with a = x_{L−1}:

  when c_L leaves, either (A) e has 4 neighbours in its own former part P_0, or (B) b1 and b2 are both still in P3.

In case (A) the three remaining P_1-neighbours of e form a K3 club (e, taken uncoloured, can move there), and one of
c_1, w, w′, w″ (the neighbours of e other than x_1 that started outside P_0) has moved into P_0. In case (B) the club
of b1, b2 is a different club and both its ends leave P3 between the exit of c_L and the exhausting entry.
If {b1, b2} = {c_1, c_L} (n bound to the same club as e), (A) must hold on every cycle from the first refill on.

## 4. The all-swap history is impossible

**Proposition C (argued and computed).** Under S3F and canonical exit, a path club c_1 … c_4 cannot be exhausted by
a chain of immediate swaps (c_j arrives at the club of x_j and x_j enters at once, j = 1, 2, 3; then c_4 arrives at
{u, n, np} = E − e and n enters).

*Proof.* In this chain no neighbour of e moves into P_0 (c_1 goes to the part of x_1, which is P_1; the other
P_1-neighbours of e do not move), so e keeps exactly 3 neighbours in P_0; n stays in the K3 component {u, n, np};
the only vertices that leave P3 are c_1 … c_4, so {b1, b2} = {c_1, c_4} and when c_4 is about to leave n has the
P3-neighbours c_4, e, x_3 only. Lemma G with a = x_3 asks for two neighbours of n in P3 − {e, x_3}. ∎
The same proof works for every even L ≥ 4.

Computed (`scen.py PURE4`, ten consecutive moments S0 … S9, 17 named vertices, `logs/PURE4_M20.log`):
INFEASIBLE in round 0 (facts only, no exchange or catalogue nogood) for M = 20, 28, already without the last
moment. With `HIST_CONSEC=1` (no unnamed vertex moves, which is what "consecutive moments" means) the three moments
S0 + S7 + S9 suffice, as do S0 + S3 + S9; it needs Lemma S (`HIST_OFF=S` is satisfiable) and S3F at E for e
(without it e may have a third P3-neighbour). This agrees with the proof line by line; S0 + S1 + S9 is satisfiable,
as the proof predicts (on the first cycle n still has c_1).

What this does **not** give: histories in which other moves happen between an exit and its refill (impure twins),
where (A) or (B) of §3 can hold. Those are the open case.

## 5. A remark on dead leftovers

If the vertex y leaving an active long cycle has no twin at that moment (no vertex outside P3 adjacent to y and its
two cycle-neighbours), its leftover is never refilled: the first refill is a twin move (C4), and a vertex that is
in P3 when y leaves cannot enter P3 later. So twin-free exits should be preferred whenever they exist; the rule of
§2 is for the case that every unmoved vertex has a twin.

## 6. Negative results of the same day (computed, one implementation)

"CLEAN" = a candidate structure that satisfies every encoded fact, has no size-enlarging exchange of up to two named
P3 vertices and no catalogue hit. It is not a graph.

| Run | Result |
| --- | --- |
| `scen.py W M=22` (forced refill at the K4 {u, x, m, mp}: each unmoved mate bound to another closed P3 component; moments B, K, C) | P4+P4, K2+P4, K2+K2, one shared K2: CLEAN. One shared P4: not converged in 900 s (76 rounds). `logs/W_M22.log` |
| `scen.py W M=24 TWN=1` (the same, and each mate bound to a long leftover is adjacent to the vertex that left it, which sits in a K3 component of the other 3-part) | P4+P4: CLEAN (60 rounds, 539 s). K2+P4: CLEAN. One shared P4: not converged in 1500 s. `logs/W_tw_M24.log` |
| `exh1.py` (one moment: a path club c1…c4 exhausted, every order of the four exits up to reflection, every placement of c1…c4 in the 3-parts, each refill adjacent to the vertex it replaces) M = 14 | every order: CLEAN for the 5 placements with no three consecutive c's in one part, INFEASIBLE (trivially: c_j c_{j+1} in one part must share a K3) for the other 3. `logs/EXH_M14.log` |
| `scen.py CAN UX=c1 M=18` (canonical exit, first refill only, as an immediate swap; moments A, B, K, C) | CLEAN in two runs (235 s, 512 s; the search is not deterministic). `logs/CAN_c1_M18.log`, candidate in `logs/CAN_c1_M18.json` |

So: the forced first refill is still consistent one level further down; an exhausted 5-cycle is consistent as a
single picture; and one canonical swap is consistent. Proposition C needs the whole chain.

Dropped: an earlier hand claim of mine (a K6 when the club of the refilling twin is activated twice between the
exit and the refill) could not be reconstructed and is not recorded anywhere.

## 7. Next

The open case under canonical exit is a finite list of named vertices: N(e) has nine. Model (A) and (B) of §3 as
scenarios (which neighbour of e moves into P_0, and when), first for {b1, b2} = {c_1, c_4}.
