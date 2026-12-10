> Export of the Claude Doc "Lemma 9′ for K2 clubs: proof write-up" (rev 17, 2026-11-09), live at <https://claude.ai/artifact/LhsQeNzZoaiYtBPpoamNQM> (private). Ledger status of everything here is *argued* (+ *computed* for §7): "Proved" below is the write-up's own wording and predates the second-reading rule in docs/STATUS.md. The code it cites (window.py, clublocal.py, feeder.py, pipeline2.py) is not in this repo yet.

# Lemma 9′ for K2 clubs: proof write-up

Nov 9, 2026 · Brian Rabern

## Statement and status

**Theorem (Lemma 9′ for K2 clubs, conditional).** Let G be 9-critical with Δ(G) = 9 and ω(G) ≤ 5, and let P be a minimum (3,3,2)-partition. Run the move sequence chosen by the strategy of §3, with the Cranston–Rabern rules (each vertex moves at most once; consecutive active components are not joined). If every active component in P3 is a triangle, no K2 club of P3 is ever exhausted (entered a third time).

The proof is a hand reduction (§5–§6) to a finite list of configurations, each excluded by a SAT computation (§7). The lemma it feeds is the last open step of the K6 argument at Δ = 9.

| Ingredient                                    | Where    | Status                                                                         |
|-----------------------------------------------|----------|--------------------------------------------------------------------------------|
| Lemma 4 (1),(2),(4),(5) for r = 2             | §3.1     | Proved (CR proofs verbatim)                                                    |
| Lemma 5(a) with a P3 target                   | §3.2     | Proved                                                                         |
| Strategy and Pairing Lemma                    | §3.3–3.4 | Proved                                                                         |
| Lemma 6 with the active club in P3 (6-R)      | §4.1     | Proved here                                                                    |
| Lemma 6 with the other club a K2 club (6-S)   | §4.2     | Proved here; check the 5(b) step                                               |
| Lemma 7 with a P3 club active                 | §4.3     | **Proof breaks; not used**                                                     |
| No 3-part club activated 4 times \[L9-3part\] | §4.4     | CR Lemma 9 proof + 6-S; Claim 1 counting checked; line-by-line rewrite pending |
| Club-local reduction                          | §5       | Proved                                                                         |
| Feeder split                                  | §6       | Proved                                                                         |
| Finite check                                  | §7       | Computed: 0 survivors, without Lemma 7-for-P3                                  |
| Path clubs (long odd cycles in P3)            | —        | Not covered                                                                    |

The finite check closes without Lemma 7 for P3 clubs, so the theorem uses only transfers proved in §4. What remains is a second reading of §4.2, the Lemma 9 rewrite in §4.4, path clubs, and an independent code check.

## Setting

G is 9-critical, Δ(G) = 9, ω(G) ≤ 5, so every degree is 8 or 9. Parts P1, P2 have r = 3 (the *3-parts*); P3 has r = 2. CR = Cranston–Rabern, arXiv 1305.3526, §2. Their Definition 1 requires every r_i ≥ 3, so every statement below that involves P3 is checked here rather than cited.

- **Partition, active component, move, club, full**: as in CR Definitions 1–5. A move takes a vertex u of the active component A to a part P_i with d\_{P_i}(u) = r_i. The club of a component follows it through the sequence.

- **Activation** of a club: a time at which it is the active component. Every activation after time 1 is created by an *arrival*, the vertex just moved into it.

- **Moved / unmoved**: a vertex has moved if it made its single move earlier in the sequence. An unmoved vertex is in its original part.

- **Exhausted**: an active component all of whose vertices have moved. A K2 club Z of P3 (component K2 before it is first entered) is active exactly after each entry; entries e1 \< e2 \< e3 with exits right after e1 and e2. The third entry exhausts it.

- **Profile** of a vertex at a time: its neighbour counts (own part, other 3-part, P3).

- **Pigeonhole** (direct): if x enters Z at e3 with P3-neighbours {u1, u2}, then x's original part equals that of u1 or u2, or (when u1, u2 come from one part) it is the other 3-part. If x shares u1's part, x is a member of u1's sender at e1, because at that time u1's own-part neighbours are exactly its K4-mates and x has not moved.

## Direct lemmas

Everything in this section is proved from scratch or by CR's own argument with r = 2; none of it is a transfer.

### 3.1 Lemma 4 with r = 2

**Lemma 4′.** For a minimum (3,3,2)-partition: (1) if the active part is P3, the active component is an odd cycle; (2) if an active vertex u moves to P3 (d\_{P3}(u) = 2), its new component is an odd cycle through u; (4) if d\_{P_a}(u) \> r_a + 1 then some part P_i has d\_{P_i}(u) \< r_i; (5) every active vertex u has d\_{P_i}(u) ≤ r_i + 1 for every other part.

*Proof.* CR's proof of (1) moves a vertex of degree \> r_j in A along a shortest path and loses ≥ r_j + 1 edges while gaining ≤ r_j; nothing uses r_j ≥ 3. Brooks with Δ(A) ≤ 2 and χ(A) = 3 gives an odd cycle. (2) is (1) applied to the partition after the move. (4) is the count d(u) ≤ 9 = 1 + 3 + 3 + 2. (5): otherwise (4) gives a part where u can be coloured, and moving u there 8-colours G. ∎

### 3.2 Lemma 5(a) with a P3 target

**Lemma 5′(a).** Let u be a vertex of an active K4 in a 3-part. Then some component T of G\[P3\] contains neighbours of u in both colour classes of T.

*Proof.* G\[P_own − u\] is 3-colourable. If no such T exists, swap the two colours inside each component of G\[P3\] so that every P3-neighbour of u gets colour 1; then u takes colour 2, and G is 8-coloured. ∎

CR's hypotheses χ(A1) ≥ 4 and χ(Ai) ≥ 3 are not used in part (a).

### 3.3 The strategy

The K6 argument needs only *one* maximal move sequence, and CR Lemmas 4–9 hold for every legal sequence. We fix:

1.  **S3F.** If some unmoved vertex of the active component has exactly 3 neighbours in the other 3-part, make such a move.

2.  **FE.** If some available move does not exhaust its target club, make one.

Under ω ≤ 5 every such move is legal: if u moves from the active K4 A into a 3-part forming the K4 A′, and A − u were joined to A′ − u, then (A − u) ∪ (A′ − u) ∪ {u} would be a K7.

### 3.4 Pairing Lemma

**Pairing Lemma.** Under S3F, let a K4 A in a 3-part send a vertex into P3. Every unmoved w ∈ A has profile (3,4,2), so degree 9, and its two P3-neighbours lie in one component of G\[P3\], on opposite sides.

*Proof.* By S3F, d_other(w) ≠ 3. By Lemma 5(a) for the 3-part target and Lemma 4′(5), d_other(w) ∈ {3, 4}, so it is 4. Then d\_{P3}(w) ≤ 9 − 3 − 4 = 2, and Lemma 5′(a) forces exactly two P3-neighbours, on opposite sides of one component. ∎

**Corollary (ping-pong).** Suppose X sends p into Z = {za, zb} at e1, za exits back into X, and X then sends q into Z. If X's other two members m1, m2 are unmoved at e1, G contains a K6.

*Proof.* At e1, q, m1, m2 are unmoved members of the sender. za then joins the component {q, m1, m2} with exactly 3 neighbours, so za ~ q, m1, m2. Each of q, m1, m2 therefore has a P3-neighbour in Z at e1, and by Pairing its other P3-neighbour is zb. With p ~ za, zb (entry) and za ~ zb, the set {za, zb, p, q, m1, m2} is a clique. ∎

So the handoff's ping-pong case with original members is ruled out, and the remaining ping-pong case has both m1, m2 earlier arrivals.

## Lemma 6, Lemma 7 and Lemma 9 with a P3 club

Lemma 6 transfers to triangle and K2 clubs with short direct proofs. Lemma 7 does not transfer when the P3 club is the active one, and Lemma 9 for 3-part clubs needs only Lemma 6.

CR Lemma 6: R, S distinct full clubs, R_t active. (a) If u ∈ R_t has ≥ 2 neighbours in S_t, u is joined to S_t. (b) If moreover v ∈ S_t has ≥ 2 neighbours in R_t − u, v is joined to R_t. Below, R or S lies in P3; the other lies in a 3-part.

### 4.1 Lemma 6, active club in P3 (6-R)

R_t = {u, r1, r2} is the active triangle of P3; S_t is a K3 component of a 3-part P_i.

*(a)* G\[P3 − u\] is bipartite: R − u is a path and the rest of P3 is 2-colourable by Lemma 4′(1). So Lemma 5(a) applies to u: it has ≥ 3 neighbours in one 3-chromatic component T of P_i. By Lemma 4′(5), d\_{P_i}(u) ≤ 4. If T ≠ S_t, u has ≥ 2 + 3 = 5 neighbours in P_i. So T = S_t, and u sees all three vertices of S_t. ∎

*(b)* R_t − u = {r1, r2}, so v ~ r1, r2; and v ~ u by (a). ∎

### 4.2 Lemma 6, other club a K2 club (6-S)

R_t = {u, r1, r2, r3} is the active K4 of P1 (wlog); S_t = {a, b} is a K2 component of P3.

*(a)* ≥ 2 neighbours in S_t means both. ∎

*(b)* Let u ~ a, b and v = a, with v ~ r1, r2. We show v ~ r3.

1.  *d\_{P1}(v) ≤ 5.* Otherwise d\_{P2}(v) + d\_{P3}(v) ≤ 3 with d\_{P3}(v) ≥ 1 (v ~ b), so d\_{P2}(v) ≤ 2. Move v into P2 (a 3-colouring extends) and u into P3. P1 − u is 3-colourable. In P3 − v + u, u's neighbours are b, now an isolated vertex, and at most one other vertex (d\_{P3}(u) ≤ 3); so P3 − v + u is bipartite. That is an 8-colouring of G.

2.  *Swap u and v.* As in step 1, P3 − v + u is bipartite and P2 is unchanged, so P1 − u + v is not 3-colourable. In P1 − u, R − u is a K3 component, coloured r1 = 1, r2 = 2, r3 = 3. If v ≁ r3, then v has ≤ 5 − 1 − 2 = 2 neighbours outside R − u (step 1, minus u, r1, r2). Permute colours in each other component of P1 − u so that those neighbours use only colours 1 and 2; then v takes colour 3. Contradiction, so v ~ r3. ∎

This replaces CR's route through Lemma 5(b), and uses u ~ b in step 1. It deserves an independent reading.

### 4.3 Lemma 7 with a P3 club

CR prove Lemma 7 one move at a time. When R1 is active and R2 = R1 − v1 becomes joined to S, they pick w ∈ R1 − v1 and apply 6(b) to a vertex of S with two neighbours in R1 − w. That needs \|R1\| ≥ 4.

- **Active club a 3-part K4, other club in P3:** \|R1\| = 4, and 6(b) is §4.2. Lemma 7 holds for these steps.

- **Active club a P3 triangle, other club a 3-part K3:** R1 − v1 − w is one vertex and the proof gives nothing. After v1 exits, {r1, r2} may become joined to S. No contradiction is known.

So time-invariance of joinedness for a mixed pair is **unproved** across steps where the P3 club is active. The computation must not rely on it (§7).

### 4.4 No 3-part club is activated four times \[L9-3part\]

CR's proof of Lemma 9 takes a shortest violating sequence: X is active at a \< b \< c, its partner Y is active at a+1 and b+1, and Claims 1–5 show V(X_c) joined to V(Y_c). The claims use only Lemma 6 between X and Y (at t = d, b, c, each with X active), so for a K2 partner they need 6-S (§4.2) and nothing else. Under ω ≤ 5 the conclusion is a K6 directly (the K4 X_c joined to the two adjacent vertices v_a, v_b of Y_c), so Lemma 7 is not needed.

The counting in Claim 1, \|Y_d ∩ Y_b\| ≥ 2, holds for a K2 partner. If Y were activated between a+1 and b+1, then b would be its third entry and the sequence would end there exhausted. So Y_d = Y_b = {v_a, v\_{b+1}}.

*Status:* proved modulo a line-by-line rewrite of CR's Lemma 9 proof with Y a K2 club. For a 3-part partner it is CR's proof verbatim.

## Club-local reduction

Every exhaustion of a K2 club Z is witnessed by a *club-local history*: the complete activation record of Z and of at most two 3-part clubs X, Y, of bounded length. Everything else in the sequence appears only through the vertices it moves into these clubs.

**Theorem 5.1.** Suppose the strategy sequence exhausts the K2 club Z at its third entry e3, all P3 active components being triangles, and \[L9-3part\] holds. Then there are clubs X ⊆ P1 and Y ⊆ P2 (Y possibly unused) such that:

1.  the entries e1, e2, e3 are sent by X (e1), by X or Y (e2) and by X or Y (e3);

2.  X and Y are each activated at most 3 times before e3, and Z is entered exactly 3 times and exited 2 times (3 times if Z is the active component at time 0);

3.  every move that changes the membership of X, Y or Z is one of those activations, entries or exits;

4.  the members of X, Y, Z before their first activation are unmoved, and leave in an order that is unique up to relabelling.

*Proof.*

1.  *Senders.* Let X be the club that sends e1 (wlog in P1). By pigeonhole (§2), the sender of e3 shares an original part with the sender of e1 or of e2, or both of those lie in P1 and e3 comes from P2. An unmoved vertex in the same part as an earlier entrant and adjacent to it is that entrant's K4-mate, so it belongs to the same club. Hence at most one club Y ⊆ P2 besides X is involved.

2.  *Bounds.* A K2 club is exhausted at its third entry, and the sequence stops at the first exhaustion. A 3-part club is activated at most 3 times by \[L9-3part\].

3.  *Membership.* Components of a part change only by an arrival (the arriving vertex has exactly r neighbours, all in one component, Lemma 4′(2)) or by a departure from the active component. Both are activations of that club.

4.  *Originals.* A member of X's component before X's first activation that had already moved would have arrived, which is an earlier activation. The original members are interchangeable before X's first activation, so their departure order can be fixed by labels.

∎

**Consequences used in §7.**

- At every moment the members of X, Y and Z are known, and each is a component of its part (clique, no further neighbours in that part).

- Moves outside the listed events never touch a club member. Between events the model lets every other vertex change part freely, which is an over-approximation.

- Original members of X, Y, Z are unmoved until their departure. Every arrival has moved by the time its club is active.

- The number of event orders is finite: 8,688 interleavings of activations and Z-entries for each starting configuration (X, Y or neither active at time 0; or Z active at time 0).

## Feeder split

Each arrival into X or Y comes from one of three places, so every club-local history refines into 3^(number of arrivals) feeder variants, at most 729.

**Lemma 6.1.** Let w arrive into X (or Y) at time t. Then exactly one of the following holds:

1.  **prev**: w is the vertex moved by the immediately preceding listed event (Z's exit returning into the club, or a departure from the other club straight into this one);

2.  **K**: the active component just before t is a K4 in the other 3-part containing w;

3.  **T**: the active component just before t is a triangle in P3 containing w.

*Proof.* The move into X is made from the active component at time t − 1, which is a K4 in a 3-part or, by the scope assumption, a triangle in P3. It lies in the other 3-part or in P3, because a move changes part. If that component is the destination of the previous listed event and no move intervenes, w is a member of it. Either w is the vertex that event just moved (prev), or that component is the feeder (K or T) with an empty gap. In every other case it is the feeder after a nonempty gap. ∎

In the model a feeder is a named active component (fresh vertices that may coincide with earlier ones through equality variables), immediately followed by w's move into the club. All constraints of §7 apply to it: its active vertices satisfy Lemma 4′ and 5(a), and native Lemma 6 holds between a K feeder and the receiving club. A T feeder is an active P3 club, so the first-exhaustion rule applies: it contains an unmoved vertex.

## Computation

All 17,376 club-local instances are UNSAT once feeders are added. Every instance with Z active at time 0 needs only the minimal set; 37 of the others need the P3 Lemma 6 transfers.

**Encoding** (window.py, clublocal.py, feeder.py, CP-SAT with lazy cuts). Vertices are named roles with pairwise equality variables, so every identification of roles is covered. Each listed event is a state: an active component (a K4 in a 3-part or a triangle in P3) and the parts of all roles. Unnamed neighbours enter only as counts per part, re-distributable between states, which is an over-approximation.

| Constraint family                                                               | Source                        | In MIN |
|---------------------------------------------------------------------------------|-------------------------------|--------|
| Components, moves, active K4 / triangle                                         | Lemma 4′ (§3.1)               | yes    |
| Lemma 5(a), 3-part and P3 targets                                               | CR; §3.2                      | yes    |
| S3F (Pairing) at every send into P3                                             | §3.3–3.4                      | yes    |
| ω ≤ 5, degree 8–9                                                               | hypothesis                    | yes    |
| X, Y, Z known components; club members frozen between events; originals unmoved | §5                            | yes    |
| No earlier exhausted P3 triangle (first exhaustion)                             | definition                    | —      |
| Every active 3-part K4 has an unmoved vertex                                    | \[L9-3part\]                  | —      |
| Lemma 6, both clubs in 3-parts                                                  | CR                            | —      |
| Lemma 6 with a P3 club (6-R, 6-S)                                               | §4.1–4.2                      | —      |
| Lemma 7, 3-part pairs                                                           | CR                            | —      |
| Lemma 7 with a P3 club                                                          | **unproved** (§4.3); not used | —      |
| FE at the final send                                                            | §3.3                          | —      |
| No induced d1-AT catalogue graph (11,604 + 81)                                  | reducibility                  | —      |

**Results.**

| Start                                             | Instances | UNSAT under MIN | Remaining | Remaining after full constraints + feeders |
|---------------------------------------------------|-----------|-----------------|-----------|--------------------------------------------|
| Z active at time 0                                | 8,688     | 8,688           | 0         | 0                                          |
| X, Y or neither active at time 0, ≤ 2 activations | 168       | 168             | 0         | 0                                          |
| X, Y or neither active at time 0, ≤ 3 activations | 8,520     | 8,483           | 37        | 0, with Lemma 7-for-P3 off                 |

Each of the 37 died either outright under the full constraints or in all of its 81–729 feeder variants.

**What the 37 need.** With native lemmas only (no P3 transfer), instance rc_1707 has a satisfiable feeder variant. With 6-R alone the same variant times out at 300 s. So the P3 transfers are genuinely used; §4.1–4.2 now proves both Lemma 6 transfers.

**Controls.**

- Histories ending at a *second* entry into Z are satisfiable, both club-locally and with feeders under the full constraints (2 of 3 sampled patterns).

- X sending both e1 and e2 with its whole history explicit is UNSAT in both the club-local and the complete-history model. The two models agree, and the ping-pong corollary of §3.4 explains it.

- Complete histories from time 0 (every move named) admit no K2 exhaustion for 5 ≤ L ≤ 10 under MIN, but do without S3F (L = 5, 6).

- An independent witness verifier rejects every mutated witness tested.

## Remaining gaps

Item 1 is settled; items 2–5 separate this from a proof of K6 at Δ = 9.

1.  **Drop Lemma 7 for P3 clubs.** Rerun the 37 hard instances with it off and both Lemma 6 transfers on (pipeline2.py, L7P3=0). Done: all 37 are UNSAT, so Lemma 7 for P3 clubs is not needed.

2.  **Second reading of §4.2** (6(b) with a K2 club) and a line-by-line rewrite of CR Lemma 9 with a K2 partner (§4.4).

3.  **Path clubs.** Allow odd cycles of length ≥ 5 as P3 active components: as Z, as departure destinations and as T feeders. The K6 argument needs Lemma 9′ for every club, so this is required.

4.  **Independent code check.** Re-implement the club-local and feeder models from §5–6, or write a witness checker for the controls. All 17,376 verdicts currently rest on one encoder.

5.  **Write-up of the K6 theorem.** Terminal analysis (handoff §3) + Lemma 9′ for all clubs ⇒ every maximal strategy sequence ends with an unmoved vertex in the active component ⇒ K6. Send to Dan Cranston with §4 flagged for checking.
