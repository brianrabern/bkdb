> **Referee note (2026-12-16, agents/referee/REPORT2.md §1.4):** Lemma S, T1, T2, T3, T4(a),(b) read as correct. **T4(c) has a gap** (omitted case: x_e's other original cycle-neighbour exits into x_e's origin part). "= 4" in T1 needs Δ ≤ 9.

# Fork A report: type B twins (2026-12-16)

Setting and notation as in `research/swap/README.md` and `SAFE_SLOT.md`: (σ, c)-minimum (3,3,2)-partition of a
9-critical G, Δ = 9, ω ≤ 5. D is the active odd cycle in P3, |D| ≥ 5; y ∈ D with cycle neighbours z, z′ (z ≁ z′);
z₂, z₂′ the next cycle vertices. x is a vertex of a K3 club T_x = {x, m, m′} of the 3-part P_b; P_a is the other
3-part. x is a **pure twin** of y if N_{P3}(x) = {z, y, z′}.

Verdict: goals (1)–(3) are **not** reached. Result of type (4), plus four new lemmas. Every lemma below is
*argued* (written here, no second reading). Computations are one implementation (CP-SAT, 1 worker).

## Lemma S (two-swap) — argued; arithmetic computed

Let v ∈ D be the active vertex, q ∈ D − v, x ∉ P3 in the 3-part P_p. If x has ≤ 1 neighbour in P3 − v − q and q has
≤ 2 neighbours in P_p − x, then exchanging x and q is admissible, hence

    d_{P3−v−q}(x) − d_{P_p}(x) + d_{P_p−x}(q) − d_{P3−v}(q) ≥ 0.

*Proof.* P3 − v − q is bipartite (D − v is a path) and x is pendant or isolated in it; q has ≤ 2 neighbours in the
3-colourable P_p − x. The left side is σ′ − σ (each of x, q trades its own-part edges; the edge xq, if any, stays
a cross edge). ∎ `check_swap2.py`: 18,539 random graph/partition instances, 0 mismatches of the σ formula.

## Lemma T1 (pure twins pin the neighbours' profiles) — argued

If x is a pure twin of y, then d_{P_b}(z) = d_{P_b}(z′) = 4, so z and z′ have profile (4 in P_b, 3 in P_a, 2 in P3)
and each is joined to a K3 club of P_a.

*Proof.* Take v = z, q = z′ in Lemma S. x has the single neighbour y in P3 − z − z′. If d_{P_b}(z′) = 3, its three
P_b-neighbours form a K3 component containing x, i.e. T_x, so z′ has two neighbours (m, m′) in P_b − x. Then
σ′ − σ = 1 − 2 + 2 − 2 = −1. ∎ This generalises Lemma 5 (no assumption on where y goes).

*Why the triangle case and K9 survive:* for |D| = 3, z′ has only one neighbour (y) in P3 − z, so the last term is
−1 and σ′ − σ = 0. The hypothesis used is z′ ~ z₂′ ≠ z, i.e. |D| ≥ 5.

## Lemma T2 (at most one of z, z′ is joined to x's club) — argued

Let x be a pure twin. z and z′ are not both adjacent to a mate of x. If z′ is adjacent to a mate of x (so, by
Lemma 6(a), joined to T_x, with one further P_b-neighbour w), then z's three P_b-neighbours other than x form a K3
full component of P_b with no neighbour z′.

*Proof.* Exchange x and z′ with z active. (P_b − x) + z′ is 3-colourable: z′ sees m, m′ and w, and w lies in another
component. By T1 the change in σ is d_{P_b}(z′) − 4 = 0, so the new partition P′ is σ-minimum, hence CR-minimum
once z is homed. In P′, z has 3 neighbours in P3 (y, z₂, x), 3 in P_b′ = P_b − x + z′ and 3 in P_a. Home z in P_b′:
by CR Lemma 4(1) its three neighbours there form a K3 full component of P_b′. If z were joined to T_x these would
be m, m′, w_z, but m ~ z′ ∈ P_b′ and m ≁ w_z. So z is not joined to T_x, and its three neighbours are a K3
component of P_b′, hence of P_b, not adjacent to z′. ∎ (c is not needed; the new tool is "a tie partition is itself
minimum, so Lemma 4(1) applies to it".)

## Lemma T3 (twin symmetry; why no static or one-step argument can work in case Y1a) — argued

If x is a pure twin and d_{P_b}(y) = 3, then y is joined to T_x, {x, y, m, m′} is a K4, and exchanging x and y
(v = z in Lemma S, tie) gives a minimum partition with the same component types in which y is a pure twin of x on
the cycle D − y + x. It is exactly the move sequence "y → P_b, then x → P3" (ping-pong). So in this case a single
type B refill is a legitimate pair of moves between two isomorphic minimum partitions. Any contradiction must use
more than one refill, or a strategy rule that forbids the ping-pong.

## Lemma T4 (entry profile and same-origin neighbours) — argued

(a) *Entry Lemma, no strategy needed.* When x, active in a K4 of P_b, has N_{P3}(x) = {z, z′}, each of z, z′ has ≥ 3
neighbours in P_b − x and ≥ 3 in P_a. *Proof.* Else put x in P3 − z′ (pendant on z) and z′ in that part: an
8-colouring of G. ∎ (Holds for K2 clubs too; in K9 all are joined, consistent.)

(b) *Parity.* Under S3F every vertex entering P3 has profile (3 in its origin part, 4 in the other, 2 in P3) at
entry. Let x_e be an arrival on the club's cycle and let a later arrival x_l refill an adjacent slot, replacing q_l.
Suppose no neighbour of x_e off the cycle changes part between the two entries. Then by (a) either x_l comes from
the part opposite to x_e's origin, or it comes from the same part and then **x_l is one of the three old K4-mates of
x_e and q_l left into that same part**. If moreover x_l is a *pure* twin of q_l and has the same origin as x_e, T1
needs d_{origin}(x_e) = 4 while q_l is still on the cycle, which is impossible without such a change of part.

(c) *Consequence.* The exhausted cycle has odd length, so two adjacent arrivals have the same origin. Hence:
**a path club cannot be exhausted by pure type B refills alone unless, for some arrival x_e, a neighbour of x_e
moves from the other 3-part into x_e's origin part between x_e's entry and the exit of an adjacent original vertex.**
Without the word "pure", the same-origin pair must be old club-mates with the replaced vertex parked in their part,
which is exactly the shape of the stored survivors ("p1 and x come from the same club X").

## Computed (static engine, copy `static_tw.py` with T2 and Lemma S for every pool vertex; d1-AT catalogue, K6-free; C5, depth 1)

| Hypothesis | Result | Witness |
| --- | --- | --- |
| pure twin at slot c2 (`OPTS=typeB,l6a,tw,swap2`) | SAT, clean after 2 rounds | `tw_d1.json` |
| … and z′ joined to x's club (`EXTRA=alpha`) | SAT, clean after 4 rounds | `tw_alpha.json` |
| … and y has four neighbours in x's part (`EXTRA=y4`) | SAT, clean after 5 rounds | `tw_y4.json` |

So the lemmas above do not make a pure twin contradictory in the one-move neighbourhood. No UNSAT was obtained.

## Residual configuration (goal 4)

A pure twin x of y on a long active cycle, with everything forced so far:

* T_x = {x, m, m′} ⊂ P_b; x ~ z, y, z′; d_{P_a}(x) ∈ {3, 4}.
* z, z′: exactly 4 neighbours in P_b (x among them), exactly 3 in P_a forming K3 clubs joined to z resp. z′ (T1).
* Not both z, z′ joined to T_x (T2). In `tw_d1.json` neither is: each has x plus three P_b-neighbours in one
  3-chromatic component (CR Lemma 5(a)).
* y: either joined to T_x with d_{P_b}(y) = 3 (K4 {x, y, m, m′}; twin symmetry T3; this is the generic survivor), or
  d_{P_b}(y) = 4 and then y can only leave to P_a.
* m, m′: club vertices next to the cycle, so Corollary 4.1 applies: in the witness each sees y and two P3-vertices
  off the cycle.

## Open

1. Forbid ping-pong by a rule and re-prove what the K2-club analysis needs, or show the rule costs nothing: e.g.
   "an unmoved member of the active K4 enters a leftover only if no unmoved member can enter a never-active component".
2. The helper event in T4(c): a neighbour w of x_e arriving in x_e's origin part. w joins a K3 club there and is
   adjacent to x_e; candidates are x_e's four neighbours in the other 3-part. Look for a swap involving w, x_e and
   x_e's old club.
3. Non-pure type B (x has further P3-neighbours that leave before the refill): T1 fails by a tie (σ and c both
   unchanged); only T4(a) is available.

Files here: `static_tw.py`, `run_tw.py`, `extra.py`, `check_swap2.py`, three witnesses, this report.
