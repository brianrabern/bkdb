# C1 is σ-free; twins of consecutive cycle vertices are adjacent (2026-12-17)

Setting and notation as in `../SIZE_FIRST.md` and `README.md` here. Status of every statement: **argued**, written
by one hand, not yet read by anyone else. Where a solver run is quoted it only re-derives a consequence.

## 1. C1 needs only the size of S3

Call a partition (v; S1, S2, S3) *admissible* if S1, S2 induce 3-colourable graphs and S3 a bipartite one, and
*size-maximum* if |S3| is maximum over all admissible partitions. A size-first (Π-minimum) partition is
size-maximum, and so is every admissible partition with the same |S3|, **whatever its σ**.

**C1 (σ-free form).** In a size-maximum partition every vertex outside S3 other than v has two neighbours in one
component of G[S3] at odd distance.

The proof in `SIZE_FIRST.md` uses nothing else: otherwise the vertex could be added to S3.
So from a Π-minimum partition one may make any exchange that keeps the partition admissible and |S3| unchanged,
without looking at σ, and apply C1 again. (C2 of `SIZE_FIRST.md` is one instance. Lemma S and Lemma 4 are not of this
kind: they compare σ.)

## 2. Adjacent-twins Lemma

Let D be the active odd cycle (any odd length ≥ 3), y its uncoloured vertex, z and z⁺ the two cycle neighbours of
y. A *twin* of a cycle vertex c is a vertex outside S3 ∪ {y} whose neighbours on D are exactly c and its two cycle
neighbours; it is *pure* if it has no other neighbour in S3 ∪ {y}. (No club hypothesis is needed here.)

**Lemma A.** Let x_y be a pure twin of y and x_z a pure twin of z, x_y ≠ x_z. Then x_y ~ x_z.
(Used: the partition is size-maximum, D is an odd cycle and a full component of G[S3 + y], Δ ≤ 9, G critical.)

*Proof.* z has at most 7 neighbours off D, at least 3 in each 3-part, and x_y, x_z are two of them. If both lie in
one 3-part P, then |N_P(z) − {x_y, x_z}| ≤ 2. If they lie in different 3-parts, one of the two parts holds exactly
3 neighbours of z, one of them a twin, so again some part P has |N_P(z) − {x_y, x_z}| ≤ 2.
Form the partition in which z⁺ is uncoloured, z is moved into P, and y and both twins are put into S3:

  S3″ = (S3 − z − z⁺) + y + x_z + x_y,   P″ = P − x_z − x_y + z,   the other 3-part minus any twin it held.

Every vertex is placed, P − x_z − x_y + z is 3-colourable (z has at most 2 neighbours in it), the other 3-part only
lost vertices, and |S3″| = |S3| + 1. So S3″ is not bipartite. In S3″ the new vertices have these neighbours:
y: x_z and x_y only (its cycle neighbours z, z⁺ are gone and D is a full component);
x_y: y only, apart from x_z (pure; its other cycle neighbours are z, z⁺);
x_z: y and the other cycle neighbour z⁻ of z, apart from x_y (pure).
If x_y ≁ x_z the new vertices form a path x_y – y – x_z – z⁻ attached to the old graph at z⁻ only (or, when
|D| = 3 and z⁻ = z⁺, a path attached nowhere), and S3″ is bipartite. Contradiction. ∎

**Lemma A′ (twins that are not pure).** Let x_y, x_z be twins of y and z with sets U_y, U_z of further neighbours in
S3 (off D). Call U_y the attachment points of x_y, and U_z ∪ {z⁻} those of x_z. If x_y ≁ x_z, then some component
of S3 − z − z⁺ contains two attachment points (of the same twin or of different twins) at odd distance.
In particular **if |U_y| + |U_z| ≤ 1 the twins are adjacent**: z⁻ lies in what is left of D, the extras do not, and
one extra alone has no partner. (For |D| = 3 drop z⁻ from the attachment points: it is z⁺, which is removed.)

*Proof.* Same partition S3″. It is bipartite exactly when the tree x_y – y – x_z can be 2-coloured consistently with
each old component; x_y and x_z are at distance 2, so all their attachment points in one component must have the
same colour. ∎

## 3. Consequences for pure twins

**Theorem P (argued).** In a size-first partition, an active odd cycle D = c_0 c_1 … c_{L−1} with L ≥ 5 cannot have a
pure twin, lying in a K3 component of a 3-part, at every one of c_1, …, c_{L−1}.
So some vertex other than c_0 has no pure twin, and the original exit rule R2 (let such a vertex leave) is always
available against pure twins. This is static: no move rule, no S3F, no ω ≤ 5. It does need the full size-first potential (the one-part step is
Lemma S, which compares σ) and the K3 hypothesis (own-degree 2 in Lemma S, and again in the last step).

*Proof.* By the Structure Lemma (README §4, first paragraph of its proof: Lemma S and degrees) all the twins lie in
one 3-part. By Lemma A consecutive twins are adjacent, hence in one K3 component; so x_1, x_2, x_3 form one
component and x_4 has no room. ∎

Computed re-derivation, L = 5: `OPTS=pure,named,tt` at M = 48 is INFEASIBLE in round 0 (`logs/pure_named_tt_M48.log`),
where `tt` adds only "consecutive twins are adjacent unless together they have two P3-neighbours off D".
Without `tt` the same model is satisfiable (README §1), so Lemma A is what excludes that witness.

Theorem P makes the Mate-twin Lemma and rule R2′ (README §4) unnecessary for pure twins. They remain as a second,
independent route (they use S3F and ω ≤ 5 but not Lemma A).

## 4. What Lemma A′ leaves for impure twins

Two consecutive type B twins need not be adjacent only if they have, together, two further P3-neighbours lying in
one component at the wrong parity. The cheapest way: each twin has one extra neighbour, and the two extras are the
two ends of an edge of P3 (a K2 club {u, u′}) or sit at odd distance on a path club. Then one K2 club can serve a
whole cycle: x_1, x_3 adjacent to u and x_2, x_4 adjacent to u′. A twin is *released* (able to refill) only after
its extra neighbours have left P3, and before the first refill each P3 component gives up at most one vertex.
So the open problem for long cycles is now this release step, at a triangle or at another long cycle.

## 4c. The same exchange at an exhausted triangle (argued, 2026-12-17, not yet read by anyone)

**Lemma E.** Let the K2 club {a, b} of P3 be entered by e1, then (after a leaves) by e2, then (after b leaves) by
e3, so that D3 = {e1, e2, e3} is active with every vertex moved. Then (S3 − e1 − e2) + a + b + e3 is not bipartite.
If no vertex of S3 other than e1, e2 is adjacent to a or b at that time, this says e3 ~ a and e3 ~ b, and then
{a, b, e1, e2, e3} is a 5-clique as soon as e2 ~ a (which C2 gives for a first refill).

*Proof.* Take e3 uncoloured. e1 is adjacent to a and b, which now lie in 3-parts, and has at most 7 neighbours
there, at least 3 in each; as in Lemma A some 3-part P has |N_P(e1) − {a, b}| ≤ 2. Move e1 into P − a − b,
uncolour e2, and put a, b, e3 into S3. The result is admissible if its bipartite part is bipartite, and that
part is larger by one. ∎

This holds in K9, where all five are adjacent anyway; it is a structural fact about exhaustion, not a contradiction.

## 4d. An engine that finds such exchanges by itself (`xch.py`, 2026-12-17)

`xch.py` runs the model of `twinall.py` in a CEGAR loop. In each candidate structure every vertex of the active
cycle and of chosen extra components of P3 (`SX=K2`, `SX=P4`, …) is named and those components are closed. For every
choice of the uncoloured cycle vertex, every set OUT of at most KMAX named P3 vertices and every set IN of |OUT| + 1
vertices (the uncoloured vertex and/or 3-part vertices with at most one unnamed P3-neighbour in total), it decides
exactly whether (S3 − OUT) + IN is bipartite and whether OUT can be placed (greedy: at most two neighbours left in
the target part). An admissible enlargement contradicts size-maximality, so the candidate is cut off by a nogood:
fix a 2-colouring of the new bipartite part; the exchange survives as long as no edge appears inside a colour class,
the unnamed counts do not grow and the placements still work.

| Check | Result |
| --- | --- |
| Self-test of the exchange finder (`xch_selftest.py`, random graphs on 8–9 vertices, all admissible partitions enumerated) | 160 true size-maximum partitions with an active odd cycle: 0 exchanges reported. 7,304 partitions one below the maximum: an exchange reported in all 7,304 |
| `OPTS=pure,named`, L = 5, M = 40, KMAX = 2 (no `tt`, i.e. without being told Lemma A) | INFEASIBLE after one round (46 exchange nogoods, 4 catalogue nogoods): `logs/xch_pure_named_M40.log` |
| `OPTS=named,xnamed SX=K2` (a twin at every slot, further P3-neighbours only in one named K2 club) | not converged: 12 rounds, 303 exchange and 460 catalogue nogoods, several intermediate candidates with no exchange of size ≤ 2; stopped (`logs/xch_named_xnamed_K2_M40.log`) |

The first exchange it found for pure twins is smaller than Lemma A's: with c0 uncoloured, take c2 out and put
x1, x2 in (one out, two in).

Limits. (1) The self-test checks the exchange finder, not the nogood generalisation; the nogood argument is in the
file header and has not been read by anyone else. (2) The engine sees one moment in time. Everything still open
(release of impure twins, refills that are not first, triangle clubs with long-cycle feeders) involves two or more
moments, so the next version needs several partitions of one named graph linked by moves, each checked this way.
(3) With every neighbour named the pool is symmetric and the loop learns one labelled pair at a time, which is slow.

## Second reading (referee agent, 2026-12-17)

`../agents/referee/REPORT4.md`. §1, Lemma A, Lemma A′ and Theorem P read as correct; wording points applied above.
Computation on 811 small instances (309 graphs; 133,883 σ-minimum and 12,728,412 further size-maximum partitions):

| Test | Count | Violations |
| --- | --- | --- |
| C1 on size-maximum partitions that are not σ-minimum | 136,433,813 | 0 (control one size below: 3,275,248 of 10,751,914 partitions fail) |
| Lemma A, placement condition holds, triangles | 17,991,088 pure pairs | 0 |
| Lemma A, placement condition holds, 5-cycles | 13,321,832 pure pairs | 0 (control on non-maximum partitions: 6 non-adjacent pairs; 22,817,086 on triangles) |
| Lemma A′ with one extra neighbour | 2,062,412 pairs | 0 |
| Lemma A′ full criterion on non-adjacent pairs | 8,087,988 | 0 (control fails 5,120 times) |

Limits: on σ-minimum partitions with |D| ≥ 5 there is no applicable pair, and none at all for |D| ≥ 7; many pairs
are clones in blow-ups; Theorem P has no graph test. The referee's round-3 brute force found one club structure
compatible with the older hand facts; with Lemma A none survives (L = 5 to 11).
Status stays "argued" until a person reads it.

## 4b. Impure twins with a blocker mate: which cascades are dead (argued, 2026-12-17, not yet read by anyone)

Hypotheses of the Mate-twin Lemma (README §4) except that x may have further P3-neighbours ("extras"): X = {x, w, m}
at time s, w unmoved, w ~ y, w a blocker, y leaves to P_a. Steps 1–2 of that proof do not use purity: at the first
activation τ1 of X after s, w has profile (3,3,3) and N_{P_a}(w) = Q is a K3 full component containing y; S3F sends
a mate across, so there is a second activation τ2 with arrival a_2 adjacent to a_1, x and the remaining mate q.
The arrivals a_1, a_2 come from P_a or are extras of x leaving P3.

| a_1, a_2 | who left at τ1 | outcome |
| --- | --- | --- |
| P_a, P_a | either | **dead**: K6 on {y, a_1, a_2} ∪ X (the Mate-twin proof verbatim) |
| extra u, then v2 from P_a | m (so q = w) | **dead**: reducible configuration, see below |
| extra u, then v2 from P_a | w | open |
| v1 from P_a, then extra u | m or w | open |
| extra, extra (two extras) | either | open |

*The dead second row.* q = w, so v2 ~ w and v2 ∈ Q = {y, v2, o}. At τ2 the vertex w is again an unmoved blocker in
the active K4, so again N_{P_a}(w) is a K3 full component containing y; it also contains m (m went to P_a at τ1 and
m ~ w). Components do not merge, so m's home club was Q: m ~ y, v2, o. Then R = {w, m, v2} is a triangle and each of
x, y, o, u is joined to R (u arrived at X, and v2 arrived at a club containing u). Among those four: x ~ y, x ~ u,
y ~ o; x ≁ o (else {x, y, o} ∪ R is a K6); y ≁ u (u was in P3 off D when y was on D). So they induce a path
o – y – x – u, or a 4-cycle if o ~ u, and G contains an induced K3 ∨ P4 or K3 ∨ C4. Both are in the d1-AT catalogue
(`data/catalogue/d1AT_minimal_6to9.g6`, checked with `research/pathclub/cat.py`). ∎

Unlike the pure case there is no structure lemma that supplies the blocker mate, so even the dead rows do not yet
give an exit rule.

Static test with impure twins allowed (`OPTS=named,tt`, L = 5, M = 40): every one of 9 CEGAR rounds SAT, 1 to 7
reducible sets left each round, stopped after 13 minutes (`logs/any_named_tt_M40.log`). Not converged, so
inconclusive; nothing suggests "a twin at every slot" is infeasible once impure twins are allowed.

**How an impure twin gets released.** Its extras must leave P3, each by being the one vertex that exits some other
active cycle. If the extra u′ sits in a K2 club {u, u′} and the triangle rule lets u leave first, a later refill
of the leftover edge makes u′ the only unmoved vertex of the new triangle, so u′ is forced out and the twin is
released. That refill of a triangle is a twin move of the kind that really occurs (K9). So refills of a long
leftover by impure twins are tied to double entries of K2 clubs, and they need not be the first refill of the
sequence. The same is true of non-twin refills (C2's alternative).

## 5. Still to check

A human reading. The tests asked for in the first draft of this section were run (table above).
