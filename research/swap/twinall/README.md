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

**Lemma.** If N_Z(m) is neither empty nor {z, z′}, then m has exactly three neighbours in the other 3-part (and
degree 9). So S3F sends some unmoved member across to the other 3-part (m qualifies; not necessarily m itself), and
x does not enter Z while such an m is an unmoved member of its K4.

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

**Consequence (argued from the computation; C5, pure twins; superseded by §4).** On an active C5 there is an unmoved vertex y such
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

## 4. Pure twins never make the first refill of a long cycle (argued; C5 step also computed) — 2026-12-16, late

This supersedes the "third activation" consequence of §3: the cascade does not exist.

Standing assumptions: G 9-critical, Δ = 9, ω ≤ 5; size-first partition; each vertex moves at most once; **S3F**: P3
is entered from an active K4 only if no unmoved member has exactly three neighbours in the other 3-part.
"6(a)" is the fact F5′ of `research/static/README.md`: a vertex of the active component with two neighbours in a K3
full component S of another 3-part is joined to S (if it has 3 neighbours in that part they are S by Lemma 4; if 4,
then otherwise the part plus the vertex is 3-colourable).

**Mate-twin Lemma.** Let y leave the active odd cycle D, |D| ≥ 5, at time s; z, z′ its cycle neighbours, Z = D − y.
Let x be an unmoved pure twin of y, in the K3 component X = {x, w, m} of the 3-part P_b. Suppose
(a) w is unmoved and w ~ y, (b) N_Z(w) is neither empty nor {z, z′} (w is a blocker), (c) y has at least four
neighbours in P_b, so y moves to the other 3-part P_a (all that is used: y leaves to the part not containing x). Then x is never the first vertex to enter Z.

*Proof.* y has two neighbours x, w in X, so y is joined to X (6(a) at time s).
Suppose x is the first to enter Z, at time t. X is a full component at s and is not activated at s (y goes to P_a),
so let τ1 ≤ t be its first activation after s, with arrival v1; N_{P_b}(v1) = X.

*Step 1.* At τ1 make w the uncoloured vertex (same sizes, same σ). d_{P_b}(w) = 3. Z is still a path component of
P3 with ends z, z′, so if d_{P3}(w) = 2 then N_{P3}(w) = {z, z′} by Lemma 4, which (b) excludes. So d_{P3}(w) ≥ 3,
hence d_{P_a}(w) = 3 exactly, and by Lemma 4 N_{P_a}(w) is a K3 full component of P_a. It contains y.

*Step 2.* By S3F, P3 is not entered at τ1. So t > τ1; let τ2 ≤ t be the next activation of x's club, with arrival v2.
v2 is adjacent to v1, to x, and to the mate q ∈ {w, m} still in the club.

*Step 3.* v1 and v2 are neighbours of x other than w, m, z, z′, y (y moved to P_a; z, z′ stay in Z). x is pure, so
at time s they were in P_a, and each stays there until it is uncoloured. Just before τ1, v1 lies in the active K4
C ⊂ P_a + g (g uncoloured). v2 ∈ P_a is adjacent to v1, so v2 ∈ C. X is still a K3 full component, and v2 has two
neighbours x, q in it, so v2 is joined to X (6(a)). In particular v2 ~ w.

*Step 4.* At τ1, v2 is a P_a-neighbour of w, so v2 lies in the K3 component N_{P_a}(w), which contains y. The
component of v2 at τ1 is C − v1. So y ∈ C, and y is adjacent to v1 and v2.

*Step 5.* {y, v1, v2} ∪ X is a 6-clique: y, v1, v2 are each joined to X and pairwise adjacent. Contradiction. ∎

Purity is used only in Step 3 (the arrivals come from P_a, not from P3).

**Structure Lemma (argued by hand for all odd L ≥ 5; computed for L = 5).** Let D = c0 c1 … c_{L−1} be an active odd
cycle and suppose each of c1, …, c_{L−1} has a pure twin x_i. Then all twins lie in one 3-part P_b, every c_i has
exactly four neighbours in P_b, and for some j the twins x_j, x_{j+1} are club-mates.

*Proof.* Lemma S with v = c_i, q = c_{i+2} (and the mirror) gives d_{part(x_{i+1})}(c_i), d_{part(x_{i+1})}(c_{i+2}) ≥ 4.
A cycle vertex has at most 7 neighbours off D and at least 3 in each 3-part, so it has 4 in only one part; chasing
this round the cycle (L − 1 is even, and c0 sees x_1 and x_{L−1}) puts all twins in one part P_b.
For 2 ≤ i ≤ L − 2 the vertex c_i has P_b-neighbours x_{i−1}, x_i, x_{i+1} and one more. If no two of the three twins
were mates, 5a (two neighbours in different K3 components ⇒ joined to one of them) would need a whole K3 component
inside these four vertices containing only one twin: impossible. So two of them are mates.
*L = 5.* c2 gives a mate pair in {x1, x2, x3}, c3 one in {x2, x3, x4}. If neither is (x2, x3): (x1,x2)&(x3,x4): c0
sees x1, x4 in different clubs, so is joined to one, hence adjacent to x2 or x3, false. (x1,x2)&(x2,x4): c1 has two
neighbours in the club so is joined to it, hence c1 ~ x4, false. (x1,x3)&(x3,x4): c3 ~ x1, false.
(x1,x3)&(x2,x4): c1 sees x1, x2 in different clubs, is joined to one, hence c1 ~ x3 or x4, false. So x2, x3 are mates.
*L ≥ 7.* At c3: (x2,x3) or (x3,x4) are mates and we are done, or (x2,x4) are mates in a club K = {x2, x4, h} joined
to c3, h ≠ x3. At c4: (x3,x4) would put x3 in K; (x4,x5) would give h = x5 ~ c3, false; so (x3,x5) are mates.
At c5: (x4,x5) lie in different clubs; (x4,x6) would give h = x6 ~ c3, false; so (x5,x6) are mates. ∎

Computed check for L = 5: `OPTS=pure,named,no23` at M = 48 (x2, x3 not adjacent) is INFEASIBLE in round 0, without T2
and without catalogue nogoods (`logs/pure_named_no23_M48.log`).

**Theorem (argued).** Under the standing assumptions, every active odd cycle D with |D| ≥ 5 whose vertices other
than the entrant are unmoved has an unmoved vertex y such that, if y leaves, no vertex that was a pure twin of y is
the first to enter D − y.

*Proof.* If some slot has no unmoved pure twin we are done. Otherwise the first paragraph of the Structure Lemma's
proof applies to any choice of twins, so there is one 3-part P_b holding every pure twin, with every c_i having
exactly four neighbours in it; fix it. Call the slot c_i *guarded* if c_i has at least four neighbours in some 3-part P_b and every unmoved pure
twin x of c_i lies in P_b and has an unmoved club-mate w ~ c_i that is a blocker for c_i. A slot with no unmoved
pure twin is trivially fine; a guarded slot is fine by the Mate-twin Lemma. If no slot were of either kind, choose for
each i an unmoved pure twin x_i witnessing that slot i is not guarded. By the Structure Lemma x_j, x_{j+1} are
mates for some j, all twins are in P_b and d_{P_b}(c_{j+1}) = 4. But then w = x_j is an unmoved mate of x_{j+1},
adjacent to c_{j+1}, with N_{D − c_{j+1}}(w) = {c_{j−1}, c_j}, while the ends of D − c_{j+1} are c_j and c_{j+2} ≠
c_{j−1}: a blocker. So x_{j+1} does not witness a failure. Contradiction. ∎

**Exit rule R2′.** From an active long cycle let leave an unmoved vertex with no unmoved pure twin, or else a
guarded one.

**What is still open after this.**
1. *Impure twins*: type B twins with one or two further P3-neighbours, which must leave P3 (each by exiting some
   other active cycle) before the refill. The Mate-twin proof breaks in Step 3 when one of the first two arrivals
   is such a neighbour coming out of P3; and the Structure Lemma has no Lemma S to start from.
2. *Refills that are not first*: by C2 a non-twin refill of a long cycle needs two later arrivals next to y in one
   component, i.e. an earlier refill, possibly of a K2 club (triangle), where twin moves are real (K9).
3. Second reading of everything in this file. The proofs are short; none has been read by anyone else, and there is
   no Δ = 9 example to test them on.

## Second reading of §2 and §4 (referee agent, 2026-12-17)

`../agents/referee/REPORT3.md`: Blocker Lemma, fact 6(a) in both uses, Mate-twin Lemma (all five steps, all 15
edges), Structure Lemma (indices, parity chase, 5a step, every L = 5 case, L = 7) and the Theorem read as correct;
wording points applied above. The Mate-twin Lemma needs only "no vertex entered Z before t", and uses moves-once,
Δ = 9, ω ≤ 5 and S3F at τ1. `no23` encodes "x2 not adjacent to x3"; the referee's extra run with x2, x3 in different
parts is also INFEASIBLE, and its independent brute force from the hand facts (L = 5, 7, 9, 11) finds exactly one
club structure, {x1}, {x2, x3}, {x4, x5}, …, {x_{L−1}}. M = 40 suffices for `named`.
Untested: no small graph has the Mate-twin hypotheses in (3,3,2) shape, so §4 rests on reading only.
Status stays "argued" until a person reads it. See also `ADJACENT.md`, which excludes that club structure outright.

## Files

`twinall.py` (model + CEGAR), `show.py` (print a witness), `witness_pure_all.json`, `logs/`.
