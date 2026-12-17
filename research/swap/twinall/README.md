# Twins on every slot: a static test of the exit rule, and the Blocker Lemma (2026-12-16, night)

Setting: size-first (Π-minimum) partition, `../SIZE_FIRST.md`. By Theorem C4 the first refill of a move sequence is a
twin move: the entering vertex x was, when y left the active cycle D, a vertex of a K3 component of a 3-part adjacent
on D to exactly z, y, z′ (a *type B twin* of y; *pure* if it has no other P3-neighbour). Rule R2 of `SIZE_FIRST.md`
says: let a vertex without a twin leave. This folder tests whether such a vertex always exists.

Status words as in the ledger. Nothing here has had a second reading.

## 1. Result: R2 cannot be justified statically (computed)

`twinall.py` asks whether **every** unmoved vertex c1..c4 of an active C5 can have a pure twin, under the facts listed
in its header (cycle facts, CR Lemma 4, Lemma 6(a), the 3-colouring form of Lemma 5(a), F6 between the 3-parts, C1,
Lemma S, fork A's T2, K6-free, d1-AT catalogue). All neighbours of cycle vertices and the mates of twins are named.

| Run | Result |
| --- | --- |
| `L=5 M=40 OPTS=pure,t2,named` | SAT, clean after 7 CEGAR rounds (135 nogoods), 26 vertices: `witness_pure_all.json` |

So "some unmoved vertex has no twin" is not forced by these facts, even for pure twins.
The twin side of the witness is what a hand derivation gives (5a at c2, c3 and T2), unique up to reflection:
all twins lie in one 3-part P_b, every cycle vertex has profile (4 in P_b, 3 in P_a, 2 on D), and the clubs are
{x1, a, a′} joined to c1, {x2, x3, m} joined to c2 and c3, {x4, b, b′} joined to c4 and c0.

## 2. Blocker Lemma (argued)

Let y leave the active cycle D (|D| ≥ 5), Z = D − y with ends z, z′, and let the first refill of Z be made by x from
the active K4 A at time t (so Z is unchanged until t). Let m ≠ x be an unmoved member of A.

**Lemma.** If N_Z(m) is neither empty nor {z, z′}, then m has exactly three neighbours in the other 3-part, so S3F
moves m there. Hence under rule R1 (S3F first) x does not enter Z while such an m is an unmoved member of its K4.

*Proof.* Any member of the active K4 can be the uncoloured vertex, so d_{P3}(m) ≥ 2, and if d_{P3}(m) = 2 the two
neighbours are the ends of a path component of P3 (CR Lemma 4, valid under Π). Z is a component of P3, so a vertex
with a neighbour in Z and exactly two P3-neighbours is adjacent to exactly z and z′. Otherwise d_{P3}(m) ≥ 3, and
with 3 neighbours in its own part and at least 3 in the other 3-part, degree ≤ 9 forces exactly 3 there. ∎

Call such a mate a **blocker** for the slot y. A blocker must itself leave x's club before x can refill.

## 3. Where the blockers are (computed, C5, pure twins)

Hypothesis `nb`: every one of the four twins has a mate that is not a blocker for its slot.

| Run | Result |
| --- | --- |
| `L=5 M=40 OPTS=pure,t2,named,nb` | INFEASIBLE, round 0, 64 s |
| `L=5 M=40 OPTS=pure,named,nb` (without T2) | INFEASIBLE, round 0, 58 s |
| `L=5 M=48 OPTS=pure,named,nb` (M = 5 + 35 + 8, enough for `named` to lose nothing) | INFEASIBLE, round 0, 121 s |
| `L=5 M=40 OPTS=named,nb` (twins need not be pure) | not converged: 11 CEGAR rounds, every round SAT with about 10 reducible sets left (stopped after 14 min). Inconclusive |

No catalogue nogood is used in the infeasible runs, and T2 is not needed.
Consistent with the hand structure of §1: for the slot c2 the mates of x2 are x3 (adjacent to c3, c4) and m (adjacent
to c3), both blockers; likewise c3; for c4 the mates b, b′ are adjacent to c0, one end of Z, only.

**Consequence (argued from the computation; C5, pure twins).** On an active C5 there is an unmoved vertex y such
that every pure twin of y has two blocker mates (possibly because y has no pure twin). Let that y leave, and suppose
the first refill of D − y is made by a pure twin x at time t. By the Blocker Lemma neither mate is then an unmoved
member of x's K4, so each has left the club or had itself arrived earlier. Either way x's club has received three
arrivals by time t and x is its last unmoved vertex: **the club is in its third activation.**
If both mates were unmoved when y left, the three arrivals v1, v2, v3 come after y's exit; they are neighbours of x,
so they come from the other 3-part P_a (the P3-neighbours of x are z, z′, which stay, and y, which goes to P_a).
They are pairwise adjacent and unmoved until they leave, so when y left they formed a K3 component T of P_a joined
to x, and T is then activated three times, each time sending into x's club.

**What this does not give.**
1. Twins that are not pure (extra P3-neighbours that leave P3 before the refill). Lemma S and T2 do not apply to them.
2. The three-activation cascade itself. Cranston–Rabern's Lemma 9 allows a 3-part club three activations, so it is
   not excluded here. It is the same shape as the survivors of `research/pathclub` (histories H3).
3. Cycles longer than 5: not run (the model needs about 70 named vertices at L = 7).
4. A second reading. The Blocker Lemma is three lines, but nobody else has read it.

## Files

`twinall.py` (model + CEGAR), `show.py` (print a witness), `witness_pure_all.json`, `logs/`.
