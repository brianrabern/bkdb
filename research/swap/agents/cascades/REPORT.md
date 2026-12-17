# Fork B: type A refills and the E2 case (2026-12-16)

Setting, lemmas and names as in `research/swap/README.md` and `SAFE_SLOT.md`. Time s: odd cycle D active in P3,
|D| ≥ 5, y ∈ D leaves for the 3-part P_a; z, z′ its cycle neighbours; Z = D − y. x: type A refiller in a K3 club of
the 3-part P_b (x ≁ y, on D adjacent to exactly z, z′), Y = its other P3-neighbours at time s (e = |Y| ≥ 2, off D).
Time t: x, in the active K4 A_t, enters Z. P_c = the 3-part other than P_b. W = neighbours of y entering P3 in (s, t).

**Verdict.** No contradiction and no bounding potential found. A type A refill survives every tool tried; §5 says why
that was to be expected (the configuration is its own mirror image under time reversal). What is proved is structure.
Nothing here contradicts K9 or the triangle case because nothing here is claimed impossible; A1–A5 hold verbatim for
K2 clubs, A6 uses z ≁ z′ (|D| ≥ 5).

Labels: **argued** = proved here by hand, no second reading. **computed** = one implementation.

## 1. Degree budget (argued)

**A1.** d(x) = 4 + e + d_c^s, where d_c^s = d_{P_c}(x) at time s, and d_{P_c}(x) at time t equals d_c^s + e − 1.
Hence e ∈ {2, 3} and (e, d_c^s) ∈ {(2,2), (2,3), (3,2)}. Under S3F only (2,3) and (3,2) occur and d(x) = 9.

*Proof.* At s: own 2 (club), P3 2 + e, and d_c^s ≥ 2 by F6. At t: own 3, P3 2, other part 3 or 4 (F3, degree ≤ 9).
Equate the two counts of d(x). Under S3F a vertex enters P3 only with profile (3,4,2). ∎

## 2. Traffic around x between s and t (argued)

**A2.** (a) A vertex of Y that leaves P3 for P_b arrives in x's own club.
(b) A P_c-neighbour of x that moves to P_b arrives in x's own club.
(c) No club-mate and no P_c-neighbour of x enters P3; a club-mate of x that leaves goes to P_c.
(d) Let A be the number of activations of x's club in (s, t] (the last one is A_t). Then 1 ≤ A ≤ 3, the A − 1 earlier
ones each send an *unmoved original* mate of x to P_c, and every arrival into x's club is in Y or is a P_c-neighbour of x.

*Proof.* (a), (b): an arrival into P_b has exactly three neighbours there, a K3 full component (F1), and x is one of
them. (c): no neighbour of x enters P3 before t (Cor. 4.2(3)); a mate leaving the active K4 goes to P_c or P3.
(d): x does not move before t and arrivals never move again; A ≤ 3 also by Lemma 9 for 3-part clubs. ∎

Balance check: with n_b, n_c the numbers of Y-vertices going to P_b, P_c and n′ the P_c-neighbours arriving in the
club, A = n_b + n′ and d_c changes by n_c + (A − 1) − n′ = e − 1. This is an identity, so it gives no bound.

**A3 (S3F).** If x's club is active at a time in (s, t) before all of Y has left, x has profile (3,3,3) there and is
S3F-eligible. So with the tie-break "among eligible members move one with three P3-neighbours", x is moved to P_c
(and never refills) unless another member of that K4 also has profile (3,3,3). With A = 1 the rule never applies.

## 3. The mirror statements for y (argued)

**A4.** A vertex of W that enters P3 from P_a does so from y's own club while that club is active (same proof as A2a).
y's neighbour set is fixed: its 3 mates on arrival, 3 or 4 vertices of the other 3-part, z, z′. So W consists of
former club-mates of y and of its neighbours in the other 3-part.

## 4. Swaps at time t (argued)

Take |W| = 2 with w1, w2 in different components of P3 (so adding y to P3 − z − z′ closes no cycle).

**Two-for-two.** z active; x, y into P3 − z − z′; z′ into T = P_a − y or P_b − x. Valid if d_T(z′) ≤ 2.
σ′ − σ = (|W| − 2) − 2 + d_T(z′) = d_T(z′) − 2. F3 on the cycle Z + x gives d_{P_a−y}(z′) ≥ 2 and d_{P_b−x}(z′) ≥ 3,
so there is never a strict drop. With T = P_a − y and d_{P_a}(z′) = 3 it is a tie with Δc = 0 (z′ replaces y in y's
triangle; x becomes an isolated vertex, +1; y merges two components, −1).

**A6 (from the tie).** In that situation z and z′ do not both have exactly three neighbours in P_a at time t.

*Proof.* If d_{P_a}(z′) = 3 the tie partition is (σ, c)-minimum with z active, so z has ≥ 3 neighbours in its part
P_a − y + z′, i.e. d_{P_a}(z) ≥ 4 (z ~ y, z ≁ z′). ∎ Weak: when no other neighbour of z, z′ changes part and a ≠ b,
both already have four neighbours in P_a at time t.

Other swaps checked, all ties or losses: (i) at t+1, exchange y and w ∈ W (y into P3, w into y's place): σ′ − σ =
2 − d_{P3}(w) ≥ 0, tie has Δc = 0. (ii) at s, x into P3 and z into x's place: σ′ − σ = d_{P_b}(z) + e − 3 ≥ 2.
(iii) Lemma 2 at the entry of w ∈ W with y in the role of the outside vertex: q ≥ 3, no constraint.

## 5. Why the swap lemmas cannot do it: time-reversal duality (argued)

Moves are reversible, minimality holds at every time, and "each vertex moves at most once" is symmetric in time.
Reverse time and exchange (x, Y) with (y, W):

| forward | reversed |
| --- | --- |
| at s: N_P3(y) = {z, z′}; N_P3(x) = {z, z′} ∪ Y | at t: N_P3(x) = {z, z′}; N_P3(y) = {z, z′} ∪ W |
| Y only leaves P3; no neighbour of x enters | W only enters P3; no neighbour of y leaves (automatic) |
| Cor. 4.1 at s: e ≥ 2 | Slot Lemma at t: \|W\| ≥ 2 |

A type A refill read backwards is a type A refill. Every inequality obtained from one minimum partition (F6, Lemmas
2–5) holds in both directions, so no combination of them can exclude type A refills. Only something that breaks the
symmetry can: a move-choice rule, or the start of the sequence (fresh components).

## 6. Symmetry breakers tried

**A7 (freshness, argued).** Two vertices of Y in one component of P3 at time s force a refill of that component
strictly inside (s, t). So for the first refill of the whole sequence, the vertices of Y lie in pairwise distinct
fresh components, each entered exactly once in (s, t). No contradiction follows.

**Exit rule R-U ("never unlock").** When a cycle D′ is active, do not let a vertex c leave if some club vertex x has
N_P3(x) = {c, a, b} with a, b the ends of a leftover (x would become a ready type A refiller), provided another
unmoved vertex of D′ can leave. Under R-U a type A refill needs a cycle D′ all of whose unmoved vertices are locked
this way. **Computed** (`unlock.py`, static engine facts F1–F6, Lemma 6(a), K6-free, d1-AT catalogue, one-move depth,
M = 44, relaxed: a, b only required to have P3-degree 1):

| Hypothesis on an active C5 | Result |
| --- | --- |
| c2 has a locked refiller | consistent, clean witness after 2 rounds |
| each of c1..c4 has one | consistent, clean witness after 3 rounds (refillers of degree 8, three sharing one K2) |
| same, refillers of degree 9 and non-adjacent ends (`STRONG=1`) | consistent, clean witness at once |

So R-U is not guaranteed a legal exit by one-move facts.

## 7. Residual scenario (what survives everything)

1. Time s: x in a K3 club of P_b, d(x) = 9, P3-neighbours z, z′, y′1, y′2 (y′i in other path components), three
   neighbours in P_c. y leaves D for P_a.
2. A neighbour w1 of y (a club-mate, from y's active K4, or a neighbour in the other 3-part) enters the component of
   y′1; y′1 leaves for P_c.
3. A second neighbour w2 of y enters the component of y′2; y′2 leaves into x's club, making it the active K4.
4. Time t: x has profile (3,4,2) with P3-neighbours z, z′ and enters Z.

**Computed instance:** `research/swap/witnesses/v5_19_swap_f6_slot.json` has exactly this shape: x ≁ vL, Y ∋ wm
(P3 → x's club, as A2a says) plus unnamed; a mate d of x leaves to P2 (A2c); the last arrival wf comes from P2;
W ∋ d2_1, a club-mate of vL (A4), plus unnamed.

## 8. Open

* A bound on type A refills per club: none found; the balance in §2 is an identity.
* R-U or A3-type rules at depth ≥ 2, and with a, b forced into one component.
* The tie trick of A6 (a tie yields a new minimum partition, apply F1/F3 there) can be iterated; only one step done.
