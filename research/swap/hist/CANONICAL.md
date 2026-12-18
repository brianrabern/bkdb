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

## 7. Where Landon Rabern's own proof stands relative to this (read 2026-12-18, afternoon)

Source read directly: `Research/thesis/VertexShuffle.tex`, proof of Lemma `HeightFunctionLemma`, and the statement and
proof outline of Theorem 2.1 of arXiv 1202.5855 (through a summarising reader).

* His partitions are of all of V(G), minimise f = Σ(‖G[V_i]‖ − r_i|V_i|) (for r = (3,3,2): σ + |V_3| up to a
  constant) and need no colourability: **every exchange is a competitor**. Ours (Mozhan, size-first) need each
  exchange to stay admissible, which is exactly where the two-for-two swap of the E1 case stalls.
* His mover is **not adjacent to the last arrival**, so that it had full degree in its part at the earlier moment he
  modifies. Out of a K4 that is impossible, and this costs +1; a twin adjacent to the vertex it replaces costs another
  +1; ejecting the two common neighbours z, z′ gains 2. So in his framework too a pure twin out of a K4 is a tie,
  not a contradiction (hand count: f changes by 2 + Δ(z) + Δ(z′), each Δ ≤ −1, with equality only when z and z′
  have 4 neighbours in the twin's part). The tie then needs a second potential.
* What the K2-club proof (`docs/K2_CLUB_LEMMA9P.md`, Theorem 5.1) did instead is a *club-local* reduction: finitely
  many clubs, finitely many event orders, each refuted. §2 above is the same reduction for a path club: under
  canonical exit the senders are E (twice), X_1, …, X_{L−1}, and the Parity Lemma is the "same part, adjacent, hence
  K4-mates" step of that proof.

## 8. The returning mate is bound to another club (argued, not read)

Notation of §2–§3: e enters the fresh club c_1 … c_L from E = {u, e, n, np} ⊂ P_0 at t0; c_1 leaves at s_1; x_1
refills at r_1; n is the entrant that exhausts the club at T; b1, b2 are the P3-neighbours of n at t0.
Assumption for this section: **x_1 ~ c_1** (true when this is the first refill of the whole sequence, C4).

**Pin.** A vertex moving into a 3-part has exactly 3 neighbours there and they are a K3 full component. So any
known neighbour in that part names the club it arrives at.

**S_n.** For t0 < t < T the P3-neighbours of n form a set S_n(t) with e ∈ S_n ⊆ {e, b1, b2, x_{L−1}}: entrants
stay in P3, and at T the set is {e, x_{L−1}}.

**Lemma H (no Case 2).** n is adjacent to no c_j. So {b1, b2} are the ends of a path component B of P3 other
than the club (a K2 club, a long club or a leftover).

*Proof.* Suppose n ~ c_1 (n ~ c_j for some j forces {b1, b2} = {c_1, c_L} by §1).
(i) c_1 does not move to P_0: by the Pin it would arrive at {u, n, np}; then n is an unmoved vertex of an active
K4 whose P3-neighbours are exactly c_L and e, which are adjacent, and c_L has a third P3-neighbour c_{L−1}; a
vertex with exactly two P3-neighbours must close an odd cycle that is a full component.
(ii) So c_1 moves to P_1, and by the Pin (x_1 ~ c_1) it arrives at the component {x_1, m, m′} of x_1.
(iii) {u, n, np} is not activated between s_1 and r_1, by the argument of (i). So when the cycle
(x_1, c_2, …, c_L, e) is active, n lies in a K3 component, its P3-neighbours are c_L and e, and Lemma G with
a = c_2 gives d_0(e) ≥ 4.
(iv) N(e) = {u, n, np, c_1, c_L, x_1, w, w′, w″}. Now x_1, c_L are in P3, c_1 is in P_1 and u, n, np in P_0, so one
of w, w′, w″ is in P_0 and (e needs 3 neighbours in P_1) the other two, say w′, w″, are in P_1, and
{c_1, w′, w″} is a K3 full component. The component of c_1 consists of c_1 and members of the K4 {c_1, x_1, m, m′}
or later arrivals; w′, w″ were in P_1 at t0, so they are m, m′, and neither has left. Hence x_1 was the first to
leave that K4, i.e. it entered P3 immediately.
(v) Then the only moves between t0 and r_1 are those of e, c_1, x_1, and w cannot have moved from P_1 to P_0. ∎

**Activations of n's component.** Let {u, n, np} (or its later form) be active at some τ ∈ (t0, T) with n unmoved.
|S_n(τ)| ≤ 3 by degree. S_n = {e, b_i} is impossible (e and b_i lie in different components of P3, so n could be
coloured). S_n = {e, x_{L−1}} occurs only after c_L has left: that is the exhausting moment. In the other cases
|S_n| = 3, n has profile (3,3,3), S3F applies, and n survives unmoved only if another unmoved member with exactly
three neighbours in P_1 is moved there instead. In particular after x_{L−1} has entered, n's component is never
active while both b1 and b2 are in P3.

**The last K4, when np is still unmoved in it (mode II).** Let the K4 at T be {u_T, n, u, np} with np unmoved. S3F
fails, so np has exactly two P3-neighbours, the ends of one path component; e is one of them, so np ~ x_{L−1}:
both mates close the same leftover. After n has entered, e has the neighbours u, np in the K3 component
{u_T, u, np}, so e ~ u_T (6a). u_T is not c_1 (moved long before), not c_L (it would be adjacent to n, Lemma H).
Hence **u_T is one of the four P_1-neighbours w of e, and {e, n, np, u, w} is a K5.** Counting N(n) at that
moment, b1 and b2 are both in P_1.

So the first exhaustion of a canonically consumed club (with a twin first refill) has this shape: a second club B
is drained at both ends before T, the vertices b1, b2 end in P_1 in K3 components, and either the last K4 contains
a K5 with e (mode II), or E's club is at its third activation (mode I). Neither is yet a contradiction.

**The exhausting move is not a twin move.** By Lemma H, n ≁ c_L. Apply C1 to the exhausted cycle with e taken as
the uncoloured vertex: c_L, which is outside P3, has two neighbours at odd distance in one component of P3 − e. On
the path x_1 … x_{L−1} n its only neighbour is x_{L−1}. So **two neighbours of c_L entered P3 after c_L left, into
one other component, at odd distance from each other** (for instance two consecutive entrants of another club).
The same holds for np in mode II.

**A rule that narrows B.** If, when S3F fails, a member bound to a K2 component whose entry does not exhaust it is
preferred over a member bound to a long path, then at t0 the mate n was not bound to such a K2 component (it
would have been sent instead of e). A twice-entered K2 leftover has no unmoved vertex, so its ends could not leave
before T. Hence under that preference **B is a long path component**, and under canonical exit it loses b1 first
and b2 last: B is saturated (all its original vertices gone) before the club of e is exhausted.

## 9. Computed checks for §8 (one implementation)

| Run | Result |
| --- | --- |
| `HIST_CONSEC=1 scen.py CAN UX=E M=18` (Lemma H step (i): c1 arrives at {u, n, np}; moments A, B, K) | INFEASIBLE in round 0 |
| `HIST_CONSEC=1 scen.py CAN UX=c1 NCL=1 M=18` (Lemma H steps (ii)–(v): c1 arrives at x1's club, x1 enters at once, n ~ c1, n ≁ x1, n has no other P3-neighbour) | INFEASIBLE in round 0; satisfiable with `HIST_OFF=S`, so it is Lemma G that decides, as in the proof |
| `scen.py CLO CP=1010 M=22` (mode II closure with B a K2 club still whole at the last cycle; moments A, L, T, F only) | CLEAN (324 s), candidate in `logs/CLO_II_B_1010_M22.json`. The other nine placements of c1…c4 were not run to the end |

`logs/LemmaH_M18.log`. The reduction of Lemma H to these two fully determined scenarios (steps (iii), (iv)) is by
hand. The CLO result says the four-moment skeleton of an exhaustion is consistent; as with Proposition C, a
contradiction can only come from accounting for every move between the moments.

## 10. Next

1. The club-local computation for a canonically consumed P4 club, as was done for K2 clubs
   (`docs/K2_CLUB_LEMMA9P.md` §5–7): clubs E, X_1, X_2, X_3, the club 𝒫 and the second club B; every activation
   an event; each event order one solver instance. Lemma R fixes the senders, Lemma H and the activation rules of §8
   cut the orders. This is the finite statement that would settle path clubs on 4 vertices under canonical exit.
2. Mode I (third activation of E's club) against the 3-part Lemma 9 of Cranston–Rabern.
3. Drop the assumption x_1 ~ c_1 (refills that are not twin moves: Slot Lemma case E2).
