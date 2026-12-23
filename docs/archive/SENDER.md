# No club is the first to be exhausted: one statement about the sender

2026-12-20. **Status: argued by the author, read by nobody.** This note reorganises three existing arguments
into one shape and adds a few receiver-independent lemmas. It proves nothing that the notes it cites do not
already claim, except §3 and §5.1, which are new and are marked. Sources: `docs/archive/LEMMA9_AUDIT.md` (3-part
clubs), `research/swap/hist/CANONICAL.md` (path clubs, Theorem T′), `docs/archive/K2_HAND.md` (K2 clubs).

## 1. The statement

G is 9-critical, Δ = 9, ω ≤ 5; a size-first (3,3,2) partition with parts P_0, P_1 (3-parts) and P3; a move
sequence under the rules of `docs/archive/LEMMA9_AUDIT.md` §5; every vertex moves once. A *club* is a component that
becomes active: a K3 of a 3-part, or a path component of P3 on L ≥ 2 vertices (a K2 club when L = 2).
A club is *exhausted* when its active component has no unmoved vertex.

> **Sender Theorem.** No club R of a 3-part sends two of its original vertices into the same club with that
> club's exhaustion as the first bad event.

(Correction after referee report 8: the first version said "does not send two of its original vertices into the
same club" without qualification. For a K2 receiver that is more than is argued: when the mates are the first two
entrants, `K2_HAND.md` §2 uses views at the third entry, so a double send into a K2 club that is never entered
again is not excluded. The qualified statement is what the reduction needs.)

**Reduction (every exhaustion is a double send).**
* *Receiver in a 3-part* (Cranston–Rabern, Lemma 9). A K3 club active four times has made three sends into two
  other parts; two go to the same part, and the later one lands next to the earlier one: same club.
* *Receiver in P3* (Parity Lemma, `CANONICAL.md` §1, any L ≥ 2). An active cycle all of whose vertices are
  entrants has two consecutive vertices that were K4-mates. For L = 2 this is: three entrants, two 3-parts.
  For L ≥ 4 under canonical exit the mates are the first and the last entrant (Lemma R(c)).

So the first bad event of a sequence is a double send by some club R: the vertex e first, at time t0, then its
mate n, at time T. The receivers differ in how the double send is refuted, and in nothing else.

Notation for a receiver in P3. R ⊂ P_0 has the original vertices e, n, z. Its arrivals are α1, α2, α3 in order
of time. K_t is R's K4 at time t. e enters the component D1 with ends c, c′; n enters the component D2 with ends
e and v. (L = 2: D2 = {e, v} is an edge. L ≥ 4: D2 = e x_1 … x_{L−1}, v = x_{L−1}, and e, v are not adjacent.)

## 2. The shape of the three proofs

| Step | 3-part receiver | path, L ≥ 4 | K2 club |
| --- | --- | --- | --- |
| P. Two mates from one club | pigeonhole on sends | Parity, Lemma R | pigeonhole on entrants |
| B. Is n bound to the receiver at t0? | — | no: Lemma H′ (rule C′, an exchange) | yes when the mates are consecutive entrants (binding); then K4 {e, n, c, c′} |
| W. Witness: R at its second activation at T | Claims 1–5 use the next activation of R instead | Proposition D (exchange) | Lemma S (K6) |
| X1. R at its third activation, order (z, e, n) | Lemma 9 is the bound itself | Proposition E | `K2_HAND.md` §2, §3, §3a, §3b |
| X2. Order (e, z, n) | | Proposition F | `K2_HAND.md` §2, §3, §3c |

Steps P and W are the same argument for every receiver in P3 (§4). Steps B and X are not: there the path proof
ends in "two ends of a path are not adjacent" or a drop of the potential, and the K2 proof ends in a K6.

## 3. The profile calculus (new; receiver-independent)

Let y be a view of an active K4 K ⊂ P_0 (any member, moved or not). It has exactly 3 neighbours in P_0, at most 4
in P_1, and 2 or 3 in P3 (Lemma 4, the colouring lemmas, degree ≤ 9). So one of:

* **homed:** y has exactly 3 neighbours in P_1. They are a K3 whole component Hm(y), and y may move there.
* **paired:** y has 4 neighbours in P_1 and exactly 2 in P3, the two ends of one path component of P3.

An unmoved member of a K4 that sends into P3 is paired (S3F fails).

**Lemma V (virtual move).** If y is homed at time t, every w ∈ Hm(y) is a view of a minimum partition in which
K − y is a K3 whole component of P_0. So if w has two neighbours in K − y, it has all three (Lemma 6(a)).
*Proof.* Moving y into P_1 is a legal move; the K4 Hm(y) + y is active; any of its vertices can be the
uncoloured one (`research/club-k6-lean/BK/Exchange.lean`, `virtual_move0`). ∎

**Lemma W (a paired member reaches across).** Let y ∈ K_T − n be adjacent to e and paired at T. Then y ~ v.
*Proof.* Its two P3-neighbours are the ends of one component; e is in P3 and is an end of D2; the other end
is v. ∎

**Arrivals.** In X1, e ~ α3: after n has entered, e is a view with the neighbours α1, α2 in the K3 whole
component {α1, α2, α3}. In X2, e ~ α2 implies e ~ α3 in the same way; e ~ α2 holds when the mates are consecutive
entrants (first and second: `K2_HAND.md` §2; second and third: the next clause, with u = e3) and, for a K2 receiver, whenever some member of the K4 at the activation in between
is adjacent to both vertices of e's component then (6-S(b)); it can fail otherwise.

**Lemma H6 (the history of R is a clique).** Let H = {e, n, z, α1, α2, α3}, all six vertices that are ever in R.
* X1: if α1 is homed at t0, then z ~ α2; if moreover α1 or α2 is homed at T, H is a K6.
* X2: if e ~ α2 and α1 or α2 is homed at T, H is a K6.

*Proof.* X1, at t0: α1 ~ z (the K4 of R's first activation) and z is in P_1, so z ∈ Hm(α1); after the virtual
move z has the neighbours e, n in K_{t0} − α1 = {α2, e, n}: z ~ α2 (Lemma V). At T, let α_i (i = 1 or 2) be
homed; α_i ~ z, so z ∈ Hm(α_i); z has n and the other of α1, α2 in K_T − α_i: z ~ α3. With Arrivals every pair
in H is adjacent. X2: z ~ α1, α2 from the K4 at the activation in between; the rest as before. ∎

Lemma H6 holds for every receiver in P3. With ω ≤ 5 it ends the argument.

**Corollary U (K2 receiver).**
* (U1) X2 with e ~ α2: K6.
* (U2) X1 with α1 homed at t0: K6.
* (U3) at t0, two members of K_{t0} − e paired with D1: K6 = D1 ∨ K_{t0}.

*Proof.* (U1), (U2): if α1 or α2 is homed at T, Lemma H6. Otherwise both are paired at T and adjacent to e, so
both are adjacent to v (Lemma W); after n has entered, the view v has α1, α2 in {α1, α2, α3}: v ~ α3. So e and v
are adjacent to all of K_T, and e ~ v. (U3): the two members are adjacent to c and c′; in the triangle {e, c, c′}
the views c, c′ have them in the K3 whole component K_{t0} − e, so they are adjacent to its third vertex. ∎

(U2′), noticed by referee report 8: in the proof of (U2) the branch "both paired at T" does not use that α1 is
homed at t0. So **X1 with α1 and α2 both paired at T gives K6 = D2 ∨ K_T with no further hypothesis.**

(U1) alone covers X2 for consecutive mates (patterns I and III of `K2_HAND.md`) in three lines, where that note
uses exits. Consistency test in the second implementation: §7.

For a path receiver the same proof gives: H is a K6, or both ends e, v of D2 are joined to K_T.

## 4. Step W for every length: the mate that closes the component is alone unmoved

**Witness Lemma.** If n enters D2 from K_T, then n is the only vertex of K_T that has never moved.

*Proof, common part.* Suppose g ∈ K_T − n has never moved. Then e, n, g are the three original vertices of R:
t0 is R's first activation, K_{t0} = {α1, e, n, g}, R is not active between t0 and T, K_T = {α2, α1, n, g}.
(1) g is paired at T and adjacent to e: g ~ v (Lemma W). n ~ v.
(2) After n has entered, e is a view with α1, g in the K3 whole component {α2, α1, g}: e ~ α2.

*L = 2* (`K2_HAND.md` §1a, Lemma S). v is in a triangle at some moment between t0 and T, when {n, g, α1} is a
K3 whole component, with the neighbours n, g: v ~ α1. After the entry v has g, α1: v ~ α2. e ~ v. So
{e, v} ∨ K_T is a K6.

*L ≥ 4* (`CANONICAL.md` §10, Proposition D, steps 3 to 8; there g is called np, α1 is u, α2 is w, v is x).
(3) With n uncoloured: uncolour v, put n and g into P3 as a K2 component, move e into P_0 or P_1. Sizes are
kept; σ changes by k − 3, resp. k_1 − 3, where k, k_1 count the neighbours of e in P_0 − n − g, resp. P_1, and
k + k_1 = 6. Minimality and Lemma 5(a) give k = k_1 = 3.
(4) The first exchange is then a tie, so its result is a minimum partition; in it v has the P3-neighbours
x_{L−2}, n, g and exactly three neighbours in each 3-part, each a K3 whole component.
(5)–(7) c_L is in P_1, in the K3 of v there; e has exactly three neighbours in P_1, the same K3 {c_L, s, s′};
s, s′ never move between t0 and T.
(8) v came from P_1 out of the K4 {v, s, s′, q}; the next move is the exit of c_L, which arrives at {s, s′, q};
the move after that must take s or s′ out; but they are still in P_1 at T. ∎

What differs is only the end: on a K2 the two ends are adjacent and the common part already gives a clique.
On a path they are not; the exchange of step 3 loses four edges and forces k = k_1 = 3, a tie that is then
followed through. (For L = 2 two of the four edges are the same edge e v, the count gives nothing, and this is
why the first transfer test, which started from step 3, failed.)

## 5. Step X: the extremal club

By the Witness Lemma, at T every member of K_T but n is an arrival: T is R's third activation, K_T =
{α3, α2, α1, n}, and R has made a third send z, before e (X1) or between e and n (X2). z goes to P_1 (in P3 it
would be a further P3-neighbour of e or n, or an entrant).

### 5.1 What is common (new)

Arrivals, Lemma W, Lemma V and Lemma H6 of §3. In words: every arrival that is adjacent to e is either paired
at T, and then adjacent to the other end v, or homed, and then its home contains z and pulls z towards the
rest of R. For a K2 receiver two paired arrivals finish (K6 = D2 ∨ K_T) and one homed arrival with the right
adjacency finishes (K6 = H). What is left for a K2 receiver after Corollary U:

* X1 with α1 paired at t0 (with a component other than D1 when the mates are consecutive) and α1 or α2 homed
  at T (by (U2′));
* X2 with e ≁ α2 (only for mates first and third, with the activation in between before the second entry).

These are done in `K2_HAND.md` by the ledgers of e1 and b, that is, with the exits of the receiver.

### 5.2 Paths, order (z, e, n): Proposition E in this notation

Activations: α1 arrives and z leaves for P_1; α2 arrives, K_{t0} = {α2, α1, e, n}, e enters; α3 arrives, n enters.
1. e ~ α3 (Arrivals).
2. N(e) = {α2, α1, n, c_1, c_L} ∪ {x_1, z, w, w′}, the last four in P_1 at t0. α3 is a neighbour of e that
   moves at T, so α3 ∈ {c_L, w, w′}; α3 = c_L would make c_L ~ n, against step B. Say α3 = w.
3. N(n) = {α2, α1, e, b1, b2} ∪ {z, v, w, v′}. After the entry n has e, v in P3 and α1, α2, α3 in P_0, so
   z, v′, b1, b2 are all in P_1.
4. Lemma 5(a) for n: three of z, v′, b1, b2 lie in one component T_n. z, b1, b2 have moved into P_1, so each
   lies in a K3; T_n contains two of them and is a K3; b1 ≁ b2 (K2 preference); so T_n = {z, v′, b_i}.
5. e after the entry has α1, α2, α3 in P_0 and z, c_1, c_L, w′ elsewhere, and b_i is not a neighbour of e.
   If exactly three of the four are in P_1 they are a K3 whole component containing z, that is T_n, which
   contains b_i: no. If all four are, three lie in one component, not T_n, so it contains c_1, c_L, w′; c_1 has
   moved, so it is a K3 and c_1 ~ c_L: no. ∎

Where L = 2 parts from this: step 2 (α3 = c_L is allowed: the ping-pong), step 4 (b1 ~ b2 is allowed) and
step 5 (c_1 ~ c_L is true). Each of the three becomes a K6 in `K2_HAND.md` instead of a contradiction.

### 5.3 Paths, order (e, z, n): Proposition F in this notation

K_{t0} = {α1, e, n, z}; α2 arrives and z leaves for P_1; α3 arrives and n enters. After the entry e has α1 and
two or three further neighbours in P_0.
* If e ~ α2 (so e is joined to {α1, α2, α3}): α2, α3 are two of the P_1-neighbours of e at t0, and steps 3 to 5
  of §5.2 go through. (Lemma H6 also gives a K6 here whenever α1 or α2 is homed at T.)
* Otherwise e has α1 and three neighbours T_0 in one other component of P_0, and its three P_1-neighbours are
  the K3 component Γ of z. If T_n ∋ z then T_n = Γ, whose other two vertices are common neighbours of e and n,
  and T_0 = {c_1, c_L, w} would be a K3: no.
* Left: T_n ∌ z. Then T_0 = {c_i, w_a, w_b}, Γ = {z, c_j, w_c}, e ≁ α2, α3. z ~ c_j with c_j in P3 at t0, so
  z was paired with the club: z ~ c_1, c_L. c_1 is the end in Γ, c_L the end in T_0, and c_L leaves after z.
  At the moment z leaves (K4 {α2, α1, n, z}), z is homed, so it has exactly 3 neighbours in P3: e, c_L and one
  more, g, not an original vertex of the club. Take z uncoloured, put z into P3 and move e into P_0:
  (P3 − e) + z is bipartite, because e separates c_L from the entrants on the leftover and g is not on c_L's
  side; P_0 + e is 3-colourable, because e has only α1, n in the K3 {α2, α1, n} and at most two neighbours
  elsewhere in P_0. So G is 8-colourable. ∎

## 6. Theorem T′ in this shape

**Theorem T′** (statement unchanged, `CANONICAL.md` §14). Under S3F, the K2 preference, canonical exit and rule
C′, with the start convention, the first bad event is not the exhaustion of a path club on L ≥ 4 vertices.

*Proof.* Suppose it is.
* **P.** The exhausted cycle has a mate edge (Parity); under canonical exit it is (e, n) with e the first entrant
  and n the last (Lemma R). So R sends e, then n, into the club; n enters D2 = e x_1 … x_{L−1}.
* **B.** n is adjacent to no vertex of the club (Lemma H′; this is where rule C′ and an exchange that lowers σ
  by one are used). So n is paired at t0 with another component, with ends b1, b2, and b1 ≁ b2 by the K2
  preference.
* **W.** n is the only unmoved vertex of K_T (Witness Lemma, L ≥ 4).
* **X.** So R made a third send z, before e or between e and n. Neither is possible (§5.2, §5.3). ∎

Old chain: Lemma R → Lemma H′ → Proposition D → Propositions E, F. New names: P, B, W, X1, X2. Nothing in the
proof has changed; what has changed is that W is stated for every L and that B and X are seen to be the only
steps that use the length.

## 7. What is one proof and what is not

One proof for every receiver in P3: the reduction (P), the Witness Lemma's common part, Arrivals, the profile
calculus, Lemma H6.

Not one proof: step B and the rest of step X. For paths they use that the two ends of a path are not adjacent
(Lemma H′ step 5, Proposition E steps 4 and 5, Proposition F) and the K2 preference. For K2 clubs the ends are
adjacent, those steps are false, and the cases they would have closed are closed by K6s that involve the
exits of the receiver. **A single argument for step X has not been found.** The nearest thing to it is Lemma H6:
the extremal club's own six vertices form a K6 as soon as one arrival is homed at the right moment.

Consistency test of Corollary U1 (one model, nobody has read it; `oracle/u1check3.py`): for every case of the
second implementation with j = 2, with virtual moves on and the K6 clause off, adding "e and z are adjacent to
the arrival in between" and "neither H nor D2 ∪ K_T is a clique" must be infeasible. Result
(`oracle/out/u1c_*.log`): infeasible in all 256 tests (128 cases, either arrival taken as the one in between).
The hypothesis alone is satisfiable in 9 of the 128 cases (`oracle/out/u1h_*.log`, first arrival), so the test
says something in those 9 and nothing in the others. Without virtual moves the model does not refute the
statement (5 candidates), as expected: Lemma V is what the proof uses.
