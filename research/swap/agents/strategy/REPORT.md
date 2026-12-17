# Fork C: porting all of Rabern's HeightFunctionLemma proof to Mozhan partitions (2026-12-16)

Everything below is **argued** (written here, no second reading) unless marked **open**. No computation was run.
Notation as in `../../README.md` and `../../SAFE_SLOT.md`: an admissible partition is (v; S1, S2, S3), S_i a partition
of V − v, χ(G[S1]), χ(G[S2]) ≤ 3, χ(G[S3]) ≤ 2; σ = Σ ||G[S_i]||; a *leftover* is a component of S3 that has been
active; a *refill* is an entry into a leftover: x enters at the two former cycle-neighbours z, z′ of the vertex y
whose exit (time s) created the leftover Z; t is the time of x's entry.

## 1. Dictionary

| Rabern (degree-constrained, all vertices in parts) | Mozhan / Cranston–Rabern |
| --- | --- |
| partition P_j, obstruction A_j ∋ x_j | state Q_j: x_j uncoloured, parts T^j of V − x_j; A_j − x_j is a component of T^j |
| f(P) = Σ (‖G[V_i]‖ − r_i |V_i|) | f̃ = σ − Σ r_i |S_i|. An uncoloured vertex homed in a part where it has exactly r_j neighbours contributes r_j − r_j = 0, so f̃(Q_j) = f(P_j) |
| c(P), h(P) | c is move-invariant (README Lemma 1); so is every |S_i| |
| moving a vertex with ≤ r_j neighbours into V_j is always allowed | a relocated vertex needs a properly colourable home; exactly one vertex may stay uncoloured |

**Observation 1 (a family of potentials).** A move replaces the uncoloured vertex by another vertex of the same part,
so |S1|, |S2|, |S3| are move-invariant. Every σ-comparison in CR Lemma 4(1),(2) and in the project's own proofs of
6-R, 6-S, Pairing and Rotation is between partitions with equal part sizes, or is an 8-colouring contradiction.
So the theory is unchanged if "minimum" means minimum for any Φ = (g(|S3|), σ, tie-break, c) in lexicographic order.
Plain σ is g ≡ 0. Rabern's f is σ + |S3| (μ = −1). **To check (open):** that CR's printed proofs of Lemmas 5(b),(c), 7, 9
also compare only equal-size partitions.

## 2. The time-s hybrid (Rabern's "move X out of P_s, x_t in, z out")

Hybrid H(X′): from Q_s (y uncoloured, on D) take z uncoloured; S3′ = T^s_3 − X′ − z + y + x; x leaves its 3-part;
each y′ ∈ X′ is put in a 3-part. Here X′ ⊇ N(x) ∩ T^s_3 − {z, z′} (the P3-neighbours of x that leave before t).

* S3′ is bipartite iff x ≁ y (then x and y are pendant on z′). The later arrivals W next to y are absent, since H is
  built on time-s parts. So H does not see E2 at all.
* Arithmetic (x in a K3 club at time s, own degree own_s(x) = 2; e_3 = edges of T^s_3 at X′):
  Δσ = 1 − e_3(X′) − own_s(x) + Σ_{y′∈X′} d_dest(y′),  Δ|S3| = 1 − |X′|.
  In f̃: Δf̃ = 2 − own_s(x) + (2|X′| − e_3) + Σ (d_dest − 3). With Rabern's hypotheses (own = r = 3, e_3 = 2|X′|,
  d_dest = 3) this is −1, his contradiction. So the port is exact.
* **Where it breaks (answers (a), (b)).**
  1. *Admissibility.* Each y′ ∈ X′ must be properly coloured in a 3-part of time s. At its own exit time y′ is active,
     i.e. it cannot be coloured into any part; its real destination is a K3 club, and adding it gives a K4. Rabern
     may form the regular component; we may not. Unless every y′ happens to have ≤ 2 neighbours in some time-s
     3-part, H(X′) is not admissible. Nothing replaces "X is independent and has full degree".
  2. *Full degree of x_t.* In a K4 step the mover is adjacent to the arrival, so at time s the refiller x has only 2
     neighbours in its part, and leaving costs +1 in f̃. Rabern's rule (mover not adjacent to the arrival) is exactly
     what gives own = r, and it cannot hold in a complete component.
  3. So the only generally admissible case is X′ = ∅, and that is Lemma 4 of SAFE_SLOT.md at time s. The time-s hybrid
     gives **nothing beyond** the time-s one-for-one swap; it does not kill E2.

## 3. What does work: put |S3| first

Take Π = (maximise |S3|; then minimise σ; then the CR tie-break; then c). By Observation 1 all partitions of a move
sequence are Π-minimum.

**Lemma C1 (maximality).** In a Π-minimum partition no admissible partition has a larger bipartite part. In particular,
for every uncoloured v and every x ∉ S3 ∪ {v}, G[S3 + x] contains an odd cycle: x has two neighbours in one component
of G[S3] on opposite sides. (Move x into S3; the 3-part it leaves stays 3-colourable.)

**Lemma C2 (refill, size version).** Let x refill the slot of y (notation above). Then x ~ y, or y has two neighbours
w1, w2 that entered P3 after time s and lie, at time t, in one component of P3 on opposite sides.
*Proof.* Uncolour z, colour x and y into P3: parts (S_a − y, S_b, (P3 − z) + x + y). If this is bipartite, |S3| grew
by one. x is pendant on z′ unless x ~ y. y's neighbours there are z′ and the set W of its other P3-neighbours; when y
left its P3-neighbours were exactly z, z′, and Z has not changed, so W consists of later arrivals, none in Z. An odd
cycle through y needs two neighbours in one component on opposite sides; z′ shares a component with no w ∈ W. ∎
(No σ arithmetic is used. Under plain σ the same swap gives only |W| ≥ 2, the Slot Lemma.)

**Lemma C3 (two arrivals in one component mean an earlier refill).** Components of S3 change only by an entry
followed by an exit, and never merge. If two vertices that entered P3 after time s are in one component at time t,
the later of them entered a leftover, at a time in (s, t).

**Theorem C4 (first refill is a twin move).** From a Π-minimum partition, with each vertex moving at most once and
any strategy: every refill (x, y) has x ~ y, or is preceded by another refill between y's exit and x's entry. Hence
the **first** refill of the sequence has x ~ y; by SAFE_SLOT Corollary 4.2, x was then a K3-club vertex adjacent on
the cycle to exactly z, y, z′ (type B).

**Corollary C5.** If twin moves (x enters the leftover of a neighbour y) never occur, no component of P3 is ever
entered twice. Then no K2 club and no path club is exhausted, and a 3-part club never sends twice into the same
P3 club. Lemma 9′ for all P3 clubs would follow without the 17,376-instance computation and without the
triangle-only hypothesis. So K6 reduces to:

> **Twin Lemma (open).** There is a strategy under which, at the first refill, the entering vertex is not adjacent
> to the vertex whose exit created the leftover.

Checks. K9: every outside vertex closes a triangle with the P3 edge, so C1 holds; a refill there is a twin move.
K2 clubs: the second entries known to be locally consistent are ping-pongs (x and y are K4-mates), i.e. twin moves,
so C4 does not contradict them. The hypothesis really used is the choice of the initial partition (maximum |S3|).
Cost of Π: the plain-σ fact "a P3 vertex with ≤ 2 neighbours in a 3-part has at least as many there as in P3"
(F6, direction P3 → 3-part) is lost. Lemmas 2–5, Rotation and Corollaries 4.1–4.2 survive (they enlarge S3 or keep sizes).

## 4. Strategy, and where the proof stops (answers (c))

Strategy R, on top of S3F and FE:
1. Active K4: if an unmoved member has exactly 3 neighbours in the other 3-part, move it there (S3F). Otherwise every
   unmoved member w has two P3-neighbours, the ends of a path component Z_w; move a w whose Z_w has never been
   active if there is one. Refill only if every unmoved member is bound to a leftover.
2. Active long cycle: let leave an unmoved vertex y for which no K3-club vertex is adjacent to exactly y⁻, y, y⁺
   (no type B twin), if there is one.

By C4 the first refill under R happens at a K4 all of whose unmoved members are bound to leftovers, and the member
that moves is a type B twin of the former occupant. **Not proved impossible.** Minimal configuration where the
argument stops (ping-pong): y leaves D into the club T = {x, m, m′} containing its twin x; in the K4 {y, x, m, m′}
no unmoved member has a 3-part move or a fresh P3 target. Extreme case: x, m, m′ all have P3-neighbourhood {z, z′};
then (Lemma 6(a)) T + y is joined to {z, z′}: K4 ∨ E2 = K6 − e for a path club, K6 for a K2 club.

One more constraint there (two-for-two, sizes equal, so valid for plain σ and Π): if two unmoved members x, m of that
K4 both have P3-neighbourhood {z, z′} and |Z| ≥ 4, then z and z′ each have a fourth neighbour in that 3-part.
(Uncolour z; x, m into P3 − z − z′ as a K2 component; z′ into the 3-part in place of m. If z′ had only x, m, m′
there, it now has y, m′: colourable, and σ drops by 1.)

What is missing is a contradiction for the twin configuration itself. x and y are interchangeable: every swap of the
pair is neutral in |S3|, σ and c, which is why no potential separates them.

## 5. Rabern's own proof and the same case (answer (d))

In the thesis text the step "d_{V_*,i_s}(x_t) = r_{i_s}" lists as possible lost neighbours of x_t only the set
X = {x_{s+1}, …, x_{t−1}} ∩ V_{s,i_s}. But x_s also left V_{s,i_s} and is still in A_s in P*. If x_t ~ x_s then x_t has
r + 1 neighbours there, moving it in costs +1, ejecting z gains 1, and the total is 0. For t = s + 1 the rule
x_{s+1} ∉ N(x_s) excludes this. For t > s + 1 it needs x_s and x_t in different parts, both different from i_s,
so k ≥ 3; nothing in the text excludes it. This is the twin case again. **Not checked against the published paper**
(Rabern, *Destroying non-complete regular components in graph partitions*); with k = 2 the proof is complete as written.
