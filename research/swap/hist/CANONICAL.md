# Canonical exit: the vertex next to the entrant leaves (2026-12-18, evening)

Status of everything here: **argued by one author (Claude), read by nobody**, plus computations with one
implementation (`hist.py`). Nothing is proved. Negative results are in §6.

Setting as in `../SIZE_FIRST.md`: size-first potential Π (|S3| maximum, then σ minimum), parts P_0, P_1
(3-colourable) and P3 = S3 (bipartite), rule S3F (P3 is entered from an active K4 only if no unmoved member has
exactly 3 neighbours in the other 3-part), every vertex moves once.

**Start convention (added after the referee's report, G1).** The initial uncoloured vertex is first placed in a
3-part where it has exactly 3 neighbours (one exists) and is counted as moved. So every active K4 contains a moved
arrival, and every vertex entering P3 comes out of such a K4. Without this, three cases are not covered: a first K4
whose fourth vertex is unmoved, mode II after that vertex has left, and a first entrant with no K4 behind it. Compatibility
with the 3-part Lemma 9 and the K2-club lemma: `../../../docs/archive/LEMMA9_AUDIT.md` §4 (argued the same night).

## 1. Two facts that hold under S3F, whatever the exit rule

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
two cycle-neighbours), its refill is not the first refill of the sequence: the first refill is a twin move (C4), and a
vertex that is in P3 when y leaves cannot enter P3 later. (Corrected after referee report 6, E1: a later refill by a
vertex not adjacent to y is possible, see §13(a). Nothing uses this remark.) So twin-free exits should be preferred whenever they exist; the rule of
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
* What the K2-club proof (`docs/archive/K2_CLUB_LEMMA9P.md`, Theorem 5.1) did instead is a *club-local* reduction: finitely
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
coloured). S_n = {e, x_{L−1}} occurs only after c_L has left; then n has profile (3,4,2) and enters, unless S3F moves another unmoved member (np) to P_1 first, in which case n stays (corrected after the referee's report, E2). In the other cases
|S_n| = 3, n has profile (3,3,3), S3F applies, and n survives unmoved only if another unmoved member with exactly
three neighbours in P_1 is moved there instead. In particular after x_{L−1} has entered, n's component is never
active while both b1 and b2 are in P3.

**The last K4, when np is still unmoved in it (mode II).** Let the K4 at T be {u_T, n, u, np} with np unmoved. S3F
fails, so np has exactly two P3-neighbours, the ends of one path component; e is one of them, so np ~ x_{L−1}:
both mates close the same leftover. After n has entered, e has the neighbours u, np in the K3 component
{u_T, u, np}, so e ~ u_T (6a). u_T is not c_1 (moved long before), not c_L (it would be adjacent to n, Lemma H).
Hence **u_T is one of the four P_1-neighbours w of e, and {e, n, np, u, w} is a K5.** Counting N(n) at that
moment, b1 and b2 are both in P_1 (this count assumes e is joined to the last K4, as it is in mode II; in general a b_i can arrive at n's club: referee, E3).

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
| `scen.py CLO CP=1010 M=22` (mode II closure with B a K2 club still whole at the last cycle; moments A, L, T, F only) | CLEAN (324 s) with the engine of 18 December, candidate in `logs/CLO_II_B_1010_M22.json`. **Out of date** (referee report 6, E2): with the engine of 19 December the referee's re-run is INFEASIBLE in round 2 (114 s, one catalogue nogood), and the stored candidate violates Lemma 5(a) at moment F. The other nine placements of c1…c4 were not run to the end |

`logs/LemmaH_M18.log`. The reduction of Lemma H to these two fully determined scenarios (steps (iii), (iv)) is by
hand. The CLO result says the four-moment skeleton of an exhaustion is consistent; as with Proposition C, a
contradiction can only come from accounting for every move between the moments.

## 10. Mode II cannot occur (argued 2026-12-18, late afternoon; read by nobody, not computed)

**Proposition D.** Under S3F, canonical exit and the size-first potential, let the club c_1 … c_L (L ≥ 4 even) be
exhausted at T by n. Then n is the only unmoved vertex of the K4 it leaves. (So that K4 is the third activation of
the club {e, n, np}: "mode I".) Lemma H and the twin assumption are not used.

*Proof.* Suppose the K4 at T is {w, n, u, np} with np unmoved (w the arrival). Write x = x_{L−1}, and Λ = e x_1 … x
for the leftover n enters.

1. *Both mates close Λ.* S3F fails, so np has exactly two P3-neighbours, the ends of one path component; np ~ e, so
   they are e and x. The same holds for n.
2. *e ~ w.* After n has entered, take e uncoloured. P_0 + e is not 3-colourable, so e has three neighbours in one
   component of P_0; it has u, np in the K3 component {w, u, np} and at most 4 neighbours in P_0. So e ~ w, u, np.
   (e ~ u because u was in e's K4: by the start convention that K4 had one moved member and e, n, np unmoved, and an
   activation of {u, n, np} before T would have sent n or np. Added after referee report 6, G2.)
3. *An exchange of equal size.* Start from the partition with n uncoloured. Uncolour x, put n and np into P3, and
   move e into P_0 or into P_1. The new bipartite part is (P3 − e − x) + n + np, in which n, np form a K2 component;
   its size is unchanged. Edges lost: np–u, np–w, e–x_1, x–x_{L−2}. Edges gained: n–np and the k (resp. k_1)
   edges from e to its neighbours in P_0 − n − np (resp. P_1). So σ changes by k − 3 (resp. k_1 − 3), and
   k + k_1 = 6. If k ≤ 2 the first exchange is admissible and lowers σ. k_1 ≥ 3 because e, taken uncoloured after
   the entry of n, needs three neighbours in P_1. Hence **k = k_1 = 3**: e has in P_0 exactly n, np, u, w and one
   more vertex g, and three neighbours R in P_1.
4. *The tie partition.* With k = 3 the first exchange is admissible ({u, w} is a K2 component of P_0 − np and g lies
   in another component) and keeps σ, so the partition Q = (x; P_0 − np + e, P_1, (P3 − e − x) + n + np) is again
   size-maximum and σ-minimum, and Lemma 4 holds in it. In Q the uncoloured x has the P3-neighbours x_{L−2}, n, np,
   so exactly three neighbours S_0 in P_0 − np + e and three neighbours S_1 in P_1, each a K3 full component.
5. *c_L is in P_1, in S_1.* c_L ~ x and c_L is in a 3-part. If c_L ∈ S_0, then e, which is in that part, adjacent
   to c_L and not to x, lies in the component of S_0. So c_L ∈ S_1.
6. *e and x are joined to the same club.* After the entry of n, e has exactly three neighbours R in P_1, so R is a
   K3 full component; it contains c_L, so R = S_1 = {c_L, s, s′}.
7. *Who s, s′ are.* They are neighbours of e in P_1 other than c_L. N(e) = {u, n, np, c_1, c_L, x_1} ∪ three more
   vertices of P_1 (at t0), one of which is w. c_1 ≁ c_L. So s, s′ are the two remaining vertices: they are in P_1
   from t0 to T and never move in between.
8. *The contradiction.* x came from P_1 (Lemma R). When x left for P3 its neighbours in P_1 were exactly its three
   K4-mates; s, s′ are neighbours of x in P_1 then, so that K4 was {x, s, s′, q}, and q is the vertex that had just
   arrived (x is unmoved, s and s′ have been in P_1 since t0). The next move is the exit of c_L, the only unmoved
   vertex of the cycle. c_L goes to P_1 (step 5), and by the Pin (c_L ~ s) it arrives at {s, s′, q}. The move after
   that takes an unmoved vertex out of the K4 {c_L, s, s′, q}: that is s or s′ (or nobody, and the sequence stops
   before T). But s and s′ are still in P_1 at T. ∎

What to check first when reading this: step 4 (Lemma 4 in a partition reached by an exchange, which needs only
size-maximum and σ-minimum), and step 3's edge count.

The history engine of 18 December reported CLO (c_4 in P_0) as CLEAN. That was not because the two-step exchange is
out of its reach: the stored candidate breaks step 2 (Lemma 5(a) for e at moment F), a fact the engine did not
impose at that moment. With the engine of 19 December the scenario is INFEASIBLE (referee report 6, E2), but through
a catalogue cut, so it is not an ω-free confirmation either. The proposition rests on the hand proof alone.

**Engine change the same hour.** `hist.py` now also searches exact *σ-exchanges*: the same exchanges as before but
of equal size, reported when σ drops (`sigma_violations`; switch off with `HIST_OFF=sig`). Self-test: 0 reports on
435 size-maximum σ-minimum partitions, 4,361 of 4,914 found on size-maximum partitions that are not σ-minimum. The
solver-side σ expression is asserted equal to the witness count every time a cut is added. Reruns in
`logs/sigma_reruns.log`.

## 11. Mode I, when np left first (argued; partly computed)

Mode I has two orders in which the club {e, n, np} loses its vertices: (np, e, n) and (e, np, n). (e and n are
original members of one club with three original members; e's K4 is its first or second activation, and by
Proposition D the K4 at T has three moved members, so T is its third. Added after referee report 6, G3.) In both, np goes
to P_1 (in P3 it would be a P3-neighbour of e or of n that the counts do not allow). Assumptions of this section:
Lemma H (so the twin assumption x_1 ~ c_1), or Lemma H′ of §14 in its place, and **b1 ≁ b2** (B long; guaranteed by
the K2 preference of §8). Only the K5 paragraph marked below needs the twin assumption itself.

**Lemma 5(a), component form.** If the uncoloured vertex a has exactly 4 neighbours in a 3-part P, at least three of
them lie in one component T of P with T + a not 3-colourable. (P + a is not 3-colourable, and a component with at
most two neighbours of a can be coloured around it.) So of two neighbours in different K3 components, a is joined to
one of the two components.

**Proposition E.** The order (np, e, n) is impossible.

*Proof.* Activations: α1 arrives and np leaves for P_1; α2 arrives, E = {α2, α1, e, n}, e enters the club; α3
arrives, the K4 is {α3, α2, α1, n}, n enters Λ.
1. e ~ α1, α2, so after the entry of n it is joined to the K3 component {α3, α2, α1} (as in Proposition D, step 2).
2. N(e) = {α2, α1, n, c_1, c_L} ∪ {x_1, np, w, w′}, the last four in P_1 at t0. α3 is a neighbour of e that moves at
   T, so α3 ∈ {c_L, w, w′}; α3 = c_L would make c_L ~ n, against Lemma H. Say α3 = w.
3. N(n) = {α2, α1, e, b1, b2} ∪ {np, x_{L−1}, w, v′} (w ~ n, and w was in P_1 at t0). At T the P3-neighbours of n are
   e and x_{L−1}, its P_0-neighbours are α1, α2, w, so **np, v′, b1, b2 are all in P_1**.
4. Lemma 5(a) for n: three of np, v′, b1, b2 lie in one component T_n. np, b1, b2 have moved into P_1, so each lies
   in a K3 component; T_n contains two of them, so it is a K3; b1 ≁ b2; hence T_n = {np, v′, b_i}.
5. e after the entry, uncoloured: outside P3 it has α1, α2, α3 in P_0 and np, c_1, c_L, w′ elsewhere, and b_i ∉ N(e).
   If exactly three of the latter are in P_1, they are a K3 full component containing np, i.e. T_n, which contains
   b_i: impossible. If all four are in P_1, three of them lie in one component T_e; T_e ≠ T_n (which holds at most
   np and v′ of them), so T_e ⊇ {c_1, c_L, w′}; c_1 has moved, so its component is a K3 and c_1 ~ c_L: impossible. ∎

Computed (`scen.py CLO MODE=Ib QP=.. FULL=..`, the four-moment skeleton with B = b1 q1 q2 b2 still whole at the last
cycle, every neighbour of e and of n named): all placements of c_1 … c_4 and of q1, q2 are INFEASIBLE in round 0 —
25 of 40 without naming the neighbours, the other 15 in each of the three ways of naming them
(`logs/CLO_Ib_P4_round0.log`, `logs/CLO_Ib_P4_full_round0.log`). The last step needs the component form of
Lemma 5(a), which was added to the engine for this (`HIST_OFF=5c` switches it off; the pairwise form used before is
weaker when a club has unnamed members). This checks one sub-case of the proposition (B on four vertices, untouched
until c_L leaves), not the proposition.

**The order (e, np, n): one configuration left.** E = {α1, e, n, np}; α2 arrives later and np leaves for P_1; α3
arrives and n enters. Let e be uncoloured after the entry of n; it has α1 and 2 or 3 further neighbours in P_0.
* If e is joined to {α3, α2, α1}: α2, α3 are two of the P_1-neighbours w of e at t0 (not c_1, c_L, by Lemma H), and
  steps 3–5 above go through unchanged. Impossible.
* Otherwise e has α1 and three neighbours T_0 in one other component of P_0, and its three P_1-neighbours are the
  K3 component Γ of np. If T_n ∋ np, then T_n = Γ, its other two vertices are common P_1-neighbours of e and n,
  and T_0 = {c_1, c_L, w} would be one K3: impossible.
* **Left:** T_n ∌ np. Then T_0 = {c_i, w_a, w_b} is a K3 component of P_0 made of three moved vertices, joined to e;
  Γ = {np, c_j, w_c} (the other end c_j of the club sits in np's component); e ≁ α2, α3; and the three P_1-neighbours
  of n other than np form one component not containing np.

**More about the configuration left** (same assumptions; argued). np ~ c_j with c_j in P3 at t0, so np was bound to
the club itself: np ~ c_1, c_L. An end that leaves for P_0 while np is still there arrives at {α1, n, np} (Pin) and
is adjacent to n, against Lemma H; c_1 leaves before np does. So **c_1 is the end in P_1 (in Γ) and c_L the end in
P_0 (in T_0), and c_L leaves after np.** *(From here to the end of this paragraph the twin assumption is used
directly, so it holds under Theorem T only, not under T′; Proposition F does not use it. Referee report 6, G5.)*
c_1 arrived at the component {x_1, m, m′} of x_1 (Pin, twin); w_c ∈ Γ never
moved, so w_c ∈ {m, m′}; e then has two neighbours in that K3 component at t0 and is joined to it. Hence
**{e, c_1, x_1, w_c, w_d} is a K5**, where {x_1, w_c, w_d} is the club of x_1 and w_d is one of the two vertices of
T_0 other than c_L. np is adjacent to e, c_1, w_c and to exactly one of x_1, w_d... if to both, K6. Two histories
remain: x_1 enters at once and np later arrives at {c_1, w_c, w_d} (then np ~ w_d, and np ≁ x_1 is needed); or w_d
leaves first and the arrival that releases x_1 is np itself (then np ~ x_1, and np ≁ w_d is needed).
Every neighbour of e and of np is now named, so this is a small fully named scenario.

**Proposition F.** The configuration left cannot occur either; so the order (e, np, n) is impossible.

*Proof.* Look at the moment τ when np leaves: the K4 {α2, α1, n, np} is active, np unmoved. np moves to P_1, so it
has exactly 3 neighbours there and 3 in P_0, hence exactly 3 in P3: e, c_L (still in P3, as c_L leaves after np)
and one more vertex g. g is not an original vertex of the club (at t0 the P3-neighbours of np were c_1 and c_L only).
Take np uncoloured, put np into P3 and move e into P_0.
* (P3 − e) + np is bipartite. The club's component is a leftover in which e separates the remaining originals
  (c_L's side) from the entrants; g is not on c_L's side, so c_L and g lie in different components of P3 − e.
* P_0 + e is 3-colourable. e ≁ α2, so in the K3 component {α2, α1, n} it has the two neighbours α1, n and can take
  the colour of α2; its other neighbours in P_0 (at most two, here called w_d, w_e) are in other components, which can be recoloured so
  that neither has that colour.
Every vertex is now coloured: G is 8-colourable. ∎

Computed (`scen.py LEFT`, that single moment, `logs/LEFT_M16.log`): INFEASIBLE when e has no further neighbour in
P_0. With one further neighbour the engine of 18 December reported a consistent candidate. **Out of date** (referee
report 6, E3): with the engine of 19 December it is INFEASIBLE in round 1, but only through K6 and catalogue cuts. The
ω-free statement, and the case of two further neighbours, rest on the second bullet above.

## 12. The statement reached

**Theorem T (argued; §1–§12 read by a referee agent, no error found given the start convention; parts computed).** Let G be 9-critical with Δ = 9, the start convention in force, with a size-first
(3,3,2) partition, and run a move sequence under S3F, the K2 preference (§8) and canonical exit (§2). Let a fresh
path club on L ≥ 4 vertices be entered, and suppose its first refill is a twin move (x_1 ~ c_1). Then the club is
never exhausted.

Chain: Lemma R (the exhausting vertex n is a mate of the first entrant e) → Lemma H (n is bound to another club B)
→ Proposition D (n is alone unmoved in its K4) → Propositions E, F (neither order of the two earlier departures
from {e, n, np} is possible). ω ≤ 5 is not used anywhere in this chain.

## 13. What is still open for path clubs

**(a) First refill not a twin move (closed in §14 by rule C′).** By C1 this needs two neighbours of c_1 to enter P3, at odd distance in one
other component, between the exit of c_1 and its refill; so some other leftover is refilled in that window, and it
cannot be the first refill of the whole sequence. Only Lemma H uses the twin assumption. Without it, n may be bound
to the club itself (n ~ c_1, c_L), and then (argued): c_1 moves to P_1, to a club containing two of e's
P_1-neighbours; n's component is not active between the exits of c_1 and c_L; e has 4 neighbours in P_0 on every
cycle from the first refill on, so one of its P_1-neighbours has moved to P_0 before that refill; Proposition D
still excludes mode II. Propositions E and F have to be redone for this case.

**(b) Engine.** Proposition D is not machine-checked (needs an exchange followed by Lemma 4). The placement rule
(at most 2 neighbours) could be widened to "at most 2 neighbours in each component".

## 14. The twin assumption removed by a choice of end (argued 2026-12-18, evening; unread)

**Rule C′ (which end leaves a fresh cycle).** When e has just entered a fresh path club, both cycle-neighbours of e
are unmoved. Among the exits available to them (an end, and a 3-part where it has exactly 3 neighbours, which form a
club A), choose one whose club A is **not joined to e**, if there is one. Later cycles have only one unmoved
neighbour of the latest entrant, so nothing else changes; every statement above holds for whichever end leaves
first.

**The rule set (fixed after referee report 6, G4).** The rules are exactly those of the table in
`../../../docs/archive/LEMMA9_AUDIT.md` §5, with rule C′ applied at every fresh long cycle and nothing overriding it. In
particular FE ("do not exhaust the target club", `docs/archive/K2_CLUB_LEMMA9P.md` §3.3) is NOT a rule for exits from a
long cycle; it survives only as the order of P3 targets at a K4 where S3F fails. If FE overrode C′, step 3 of
Lemma H′ would have no basis.

**Lemma H′.** Under S3F, canonical exit with rule C′ and size-first, the vertex n that exhausts the club is adjacent
to no c_j. No assumption on the first refill.

*Proof.* Suppose n ~ c_1, the end that leaves first; then n ~ c_1, c_L (§1), and n is unmoved in the K3 component
M = E − e.
1. On the first cycle n has the P3-neighbours c_L, e, c_1. Lemma G with c_1 in the role of "e" and a = c_L: n has
   only e in P3 − {c_1, c_L}, so c_1 has 4 neighbours in P_0, hence exactly 3 in P_1. The same for c_L. So each
   end can only leave for P_1, to its club A_1, resp. A_L.
2. M is not active between the exits of c_1 and c_L (n would have exactly the P3-neighbours c_L, e, which are
   adjacent and, the leftover having at least 4 vertices, are not its two ends; reason corrected after the referee's
   reading). On the cycle after the first refill, Lemma G with a = c_2 gives
   e four neighbours in P_0 and three in P_1; the three are a K3 full component containing c_1; its other two
   vertices w′, w″ are P_1-neighbours of e that never moved, so they belong to A_1, and e, having two neighbours
   in the club A_1 at t0, is joined to it (Lemma 5(a)).
3. By rule C′, c_1 was allowed to leave for a club joined to e only because c_L's only exit also leads to a club
   joined to e. e has 4 neighbours in P_1, so it is joined to one club there: A_L = A_1 = W = {w′, w″, a}.
4. After c_1 arrives, the vertex that leaves the K4 {c_1} ∪ W is a (w′, w″ stay, by step 2). a ~ e and a ~ c_L,
   both in P3, adjacent to each other, and c_L has the further neighbour c_{L−1}: a cannot enter P3. So a moves
   to P_0, and not to M (step 2). (In particular a ≠ x_1, which has to enter P3.)
5. Now take a uncoloured. c_L has exactly the P_1-neighbours w′, w″ (its three were W; a has left; c_1 ≁ c_L) and
   the P3-neighbours c_{L−1}, e; n has the P_0-neighbours of its K3 and the P3-neighbours c_L, e. Move c_L into P_1
   and n into P3. Both parts stay admissible, |P3| is unchanged (P_1 gains c_L and P_0 loses n: Π compares all admissible partitions
   with |S3| maximum, whatever |P_0| and |P_1| are), and σ changes by 2 + 1 − 2 − 2 = −1. ∎
   (Referee report 6, N1: step 4 is not needed; any z ∈ W can be the uncoloured vertex here.)

Computed (`HIST_CONSEC=1 scen.py H2`, moments t0 and the K4 {c_1} ∪ W, `logs/H2_M18.log`): INFEASIBLE when both
ends are joined to W; a consistent candidate when c_L is not (so rule C′ is doing the work). The referee found
that the engine's refutation goes through K6 cuts, so it does **not** confirm that the lemma is free of ω ≤ 5; that
rests on step 5 by hand.

Referee agent (REPORT5.md, section "Section 14"): rule C′ well defined and without conflict with §1–§12; steps 1–5
correct, with the reason in step 2 and the remark in step 4 corrected as above; Propositions E and F use Lemma H
only through "n is adjacent to no c_j".

**Consequence.** Inside the chain Lemma R → Proposition D → Propositions E, F, Lemma H was the only place the twin
assumption entered (the K5 paragraph of §11 uses it directly and is outside the chain). Replacing it by Lemma H′:

**Theorem T′ (argued; read by two agents, by no person).** Let G be 9-critical with Δ = 9. Take partitions that are
Π-minimum among ALL admissible partitions with |S3| maximum (whatever |P_0|, |P_1|), the start convention, and the
rule set fixed above (S3F, the K2 preference, canonical exit, rule C′ at every fresh long cycle, nothing overriding
it). Then the first bad event of the sequence is not the exhaustion of a path club on L ≥ 4 vertices. (Statement
completed after referee report 6, G1; "ever exhausted" and "first bad event" are the same here, since the sequence
stops at a bad event.)

## 15. Referee report (agent, 2026-12-18; `../agents/referee/REPORT5.md`)

An independent agent read §1–§12 line by line (not §14, written while it worked).
* **Verdict:** no step of Lemma R → Lemma H → Proposition D → Propositions E, F could be broken. Lemma G,
  Proposition C, the Pin, the component form of Lemma 5(a) and the case analysis of §11 are read as correct and
  exhaustive.
* **Gap G1:** the note assumed every K4 has a moved arrival. Fixed by the start convention above; its compatibility
  with the other lemmas of the programme is open.
* **Errors E2, E3:** two sentences of §8, neither used later; corrected in place.
* **Must-fail test:** §1–§4 carry over verbatim to (3,2,2) at Δ = 8 and (2,2,2) at Δ = 7 and are harmless there;
  §8–§11 need K4/K3 clubs in both other parts, so only (3,3,2). In C5[K3] and five relatives no size-first
  partition has a P3 path component on 4 or more vertices, so the theorem is vacuous there: **the test has no power
  against §8–§11.**
* **Computed by the referee (own code):** on 324,142 size-first partitions, 0 violations of the Pin (292,981
  tests), of Lemma 5(a) (266,316) and of Lemma G (44,320, of which 2,962 tight); on partitions that are not
  σ-minimum Lemma G fails 1,433 times (so the test is not vacuous). 1,261,400 rule-following walks: 0 exhaustions,
  only 4 refills of a long club, and the hypothesis of Proposition D never occurred. Four engine runs reproduced.
* **Not verified by computation:** Lemma H, Propositions D, E, F, the Parity Lemma, Lemma R(c). They rest on two
  readings (author, referee agent) and no instance.

## 15. Next

1. A person's reading. The referee agent has now read §1–§12 and §14.
2. The K2-club lemma with long cycles present: all 189 club-local cases refuted by computation (`K2X.md` §9); the case splits are by hand. What it needs now is a reader, and a second implementation.
3. Done the same night, argued: the rules can be followed together, the start convention is compatible, and no
   3-part club is the first to be exhausted whatever its partner (`../../../docs/archive/LEMMA9_AUDIT.md`).

## 16. Second referee report (agent, 2026-12-19; `../agents/referee/REPORT6_T.md`)

An agent that had not seen the work read all of this note, `SIZE_FIRST.md`, `SAFE_SLOT.md`, the audit and the
paper's Lemmas 4–7 line by line, and opened REPORT5 only afterwards. Verdict: it could not break any step of
Lemma R → Lemma H′ → Proposition D → Propositions E, F for any even L ≥ 4, and found no way to exhaust a path club
that escapes the chain; no chain step rests on a solver run. Its findings are worked into the text above and marked:
E1 (§5 too strong), E2 and E3 (two "consistent" engine results that are out of date), G1 (hypotheses missing from
the statement of T′), G2, G3 (one sentence each), G4 (FE against rule C′: the rule set is now fixed in §14), G5
(the K5 paragraph of §11 needs the twin assumption and is outside the chain), N1–N6. It agrees with every verdict
of REPORT5. Limits, in its words: no configuration of §8–§14 occurs in any test graph, the engine runs are L = 4
skeletons, and all three readings (author, REPORT5, this one) are by agents. Status stays "argued".

## 17. Engine results quoted in this note and the clause errors of 19 December

Referee report 7 (`../agents/referee/REPORT7_NOGOODS.md`) found four unsound clause constructions in `hist.py`
(and one of them in `../twinall/xch.py`); see `K2X.md` §11. Every "INFEASIBLE after cuts" quoted in this note
(§4, §9, §11, §14: scenarios CAN, CLO, H2, LEFT, EXH, PURE4 and the like) was computed with the engine before the
fix and **has not been re-run**; results "INFEASIBLE in round 0" do not involve clauses and are not affected;
"consistent" results remain consistent candidates. By referee report 6 T no step of the chain to Theorem T′ rests
on a solver run, so the theorem is not affected; the quoted runs are illustrations until re-run.
