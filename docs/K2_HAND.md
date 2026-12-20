# K2 clubs by hand: a K2 component is joined to a K4

2026-12-19/20. **Status: argued by the author (the model that wrote the rest of this repository) in one sitting;
read by nobody.** The two constraint engines (`research/swap/hist/k2x.py`, `research/swap/agents/implementer/`)
refute the same cases, which is consistent with the arguments here and is not a check of them.
Appendix A of the implementer's report is used in two places; I re-read it line by line and found no gap.

What this note does: it replaces part of the 189-case computation of `research/swap/hist/K2X.md` by short
arguments that end in an explicit K6. **Pattern I (36 cases) is done completely, pattern III except one
sub-family, pattern II not at all.** Every K6 found has the same shape: the two vertices of a K2 component of P3,
joined to a K4 of a 3-part.

## 1. Setting and tools

G is 9-critical, Δ = 9, ω ≤ 5; a size-first (3,3,2) partition, parts P_0, P_1 (3-parts) and P3; a rule-following
move sequence; Z = {a, b} is a K2 component of P3 and its exhaustion is the first bad event: e1 enters, a leaves,
e2 enters, b leaves, e3 enters. T1 = {e1, a, b}, T2 = {e1, e2, b}, T3 = {e1, e2, e3} are the three triangles.
Patterns, as in `K2X.md` §1: I (e1, e2 are K4-mates), II (e1, e3), III (e2, e3).

Tools, with where they come from. "View" means: the named vertex is taken as the uncoloured vertex.

* **(V) Views.** Every vertex of an active K4 or triangle can be taken as the uncoloured vertex; the partition is
  again minimum (`lean/BK/Exchange.lean`, `triangle_exch_b`, `virtual_move0/1`).
* **(C) Counts.** A view u in a triangle has exactly 2 neighbours in P3 and at most 4 in each 3-part
  (Lemma 4(1), 4(5)); if it has exactly 3 in a 3-part, they form a K3 that is a whole component (Lemma 4(2)).
  A vertex that moves into a 3-part has exactly 3 neighbours there, a K3 whole component.
* **(J) Joining.** A view u that has at most 2 neighbours in a 3-part outside a K3 whole component of that part is
  adjacent to all three of its vertices. (Lemma 6(a), colouring only: `lean/BK/Lemma6a.lean`, `lemma_6a`.)
  With (C): a view in a triangle with two neighbours in a K3 whole component is adjacent to the third.
* **(P) Profile and Pairing.** An unmoved member of a K4 that sends into P3 has 3 neighbours in its part, 4 in the
  other 3-part and 2 in P3, and the two lie in one component of P3 (S3F fails; `docs/K2_CLUB_LEMMA9P.md` §3.4).
  Consequence (**binding**, `K2X.md` §1): in pattern I, e2 ~ a; in pattern III, e3 ~ b.
* **(D) Club dynamics.** Components of a 3-part that are ever active are K3; they change only by an arrival
  (which makes a K4) followed by the departure of an unmoved member; they never merge; a vertex moves once; before
  the first bad event every active K4 has an unmoved member. So if x has not moved and lies in the component of v
  at a later time, it lay in the component that v joined.
* **(D4)** In pattern I the club R is never active after it has sent e2 (`docs/LEMMA9_AUDIT.md`, corollary D4).
* **(A) Ping-pong.** A club cannot send two members into a K2 component with the vertex that leaves in between
  returning to the club: this gives a K6 (`research/swap/agents/implementer/REPORT.md`, appendix A; argued there
  from (P), (C), (J) used on two partitions that are only colourable, C1 and the start convention).

**Lemma K (K2 ∨ K4).** Let e, e′ be adjacent, both in the triangle at two views t < t′. Let a club C of a 3-part
be a whole component {v, x, y} at t and {v, x, v′} at t′, where v′ arrived in between and y left. If e and e′ are
each adjacent to v and v′, or to v and x, then {e, e′, v, x, y, v′} is a K6.
*Proof.* At t′ the view e has two neighbours in {v, x, v′}, so is adjacent to all three (J). At t it has the two
neighbours v, x in {v, x, y}, so e ~ y. The same for e′. {v, x, y, v′} is the K4 at the arrival of v′. ∎

## 2. Pattern I: the first two entrants are mates

R ⊂ P_0 sends e1 at m1 and e2 at m2. R at m1 is {e1, e2, g1, g2}. Between m1 and m2 R is activated j times
(j ≤ 2), the last time to send e2: R at m2 is {e2, g1, g2, w1} (j = 1) or {e2, g1, w1, w2} (j = 2; then g1 is the
arrival at m1, g2 is unmoved at m1 and leaves at the activation in between). S ⊂ P_1 sends e3.

**Neighbourhoods.** By (P), N(e1) = {e2, g1, g2} ∪ Q1 ∪ {a, b} with Q1 the four neighbours in P_1 at m1, and
e3 ∈ Q1. By (P) and binding, N(e2) = {e1, g1, g2} ∪ Q2 ∪ {a, b}, e3 ∈ Q2. Both have degree 9.

**Arrivals.** e1 is adjacent to every arrival at R after m1. For the last one: view e1 at T2; R minus e2 is a K3
whole component containing two neighbours of e1 (g1, g2 for j = 1; g1, w1 for j = 2, once e1 ~ w1 is known); (J).
For w1 when j = 2: at that activation the K4 is {w1, e2, g1, g2}; take e2 as the view; its P3-neighbours are
exactly e1, b (at m1 they were a, b; a third one would have entered P3 since then and would still be there at
m2), and {e1, b} is a whole component (an entry into it would be the second entry), so e2 can enter and e1 can be taken as the view of the
triangle {e1, e2, b}; then {w1, g1, g2} is a K3 whole component with two neighbours of e1; (J).
So for j = 1 and a ≠ w1: Q1 = {e3, w1, x, y}; e2 ~ w1 as well (K4 at m2).

**Proposition I.** In pattern I, G contains a K6 or a view has five neighbours in a 3-part. So pattern I does
not occur.

*Proof.* p_a, p_b are the parts a, b move to. R′ is R at m2 minus e2; by (D4) its vertices stay in P_0.

**(i) p_a = p_b = 1.** b moves into P_1 with exactly 3 neighbours, a K3 whole component (C); a ∈ P_1, a ~ b, so
it is a's component: the K4 is {b, a, z, c}; an unmoved one of z, c leaves, say c. At T3 the component of a is
{a, b, z′}, where z′ = z or a later arrival that replaced z. The view e1 at T3 is adjacent to a, b, hence to z′
(J). Every neighbour of e1 that is in P_1 at T3 was in P_1 at T2 (a member of Q1, or g2 which left R before m2),
so z′ = z. Lemma K with t = T2, t′ = T3, v = a, x = z, y = c, v′ = b (e2 ~ a, b by binding):
**K6 = {e1, e2, a, b, z, c}.** Neither e3 nor j is used.

**(ii) p_a = p_b = 0.** If a is not an arrival at R: at T3 the view e1 has the neighbours of R′ in P_0 (g1, g2, w1
or g1, w1, w2, by Arrivals) and a and b: five, against (C). If a is an arrival at R, then a ∈ R′, and b, which
moves into P_0 with a K3 whole component as neighbourhood and is adjacent to a, joins R′: R is active again,
against (D4).

**(iii) p_a = 0, p_b = 1, a not an arrival at R.**
*j = 1.* At T2 the view e1 has g1, g2, w1, a in P_0, so its other three neighbours e3, x, y are in P_1 and form
a K3 whole component (C). At T3 it has the same four in P_0 and b, x, y in P_1: a K3 whole component. b moves
right after T2, so by (D) it joined {e3, x, y}, and e3 left the K4 {b, e3, x, y} at once: this K4 is S. The view
e2 at T3 has g1, g2, w1, a in P_0, hence exactly three neighbours in P_1, a K3 whole component containing b:
e2 ~ x, y. **K6 = {e1, e2, b, e3, x, y}.**
*j = 2.* Q1 = {e3, w1, w2, q}. At T2 the view e1 has g1, w1, w2, a in P_0, so g2, e3, q are in P_1 and form a
K3 whole component: g2 joined the club of e3. As for j = 1, b joins {g2, e3, q}, e3 leaves at once, and
e2 ~ q from its view at T3. **K6 = {e1, e2, b, e3, g2, q}.**

**(iv) p_a = 0, a = w1.**
*j = 1:* this is the ping-pong (A): K6.
*j = 2:* the K4 at the activation in between is {a, e2, g1, g2}; g2 leaves, and is in P_1 at T2 (it is a
neighbour of e1 and not in P3). g2 is unmoved at m1 and adjacent to a, so by (P) g2 ~ b. If p_b = 0 see (ii).
If p_b = 1: b joins the component of g2, a K3 {g2, t, t′}; say t′ leaves. At T3 the component is {b, g2, z′}
and e1 ~ z′ (J), z′ ∈ Q1, so z′ = t was there at T2. Lemma K with v = g2, x = t, y = t′, v′ = b:
**K6 = {e1, e2, b, g2, t, t′}.**

**(v) p_a = 1, p_b = 0.** b is not in R′ (D4).
*j = 1.* At T3 the view e1 has g1, g2, w1, b in P_0, so a, x, y in P_1 form a K3 whole component; the same for
e2, so e2 ~ x, y. By (D), a joined a club {x, y, c} and c left at once. The view e1 at T1 has x, y in that K3
and two more neighbours in P_1, so e1 ~ c (J): c ∈ {w1, e3}. c leaves right after T1 and e3 does not move before
T2, so c = w1. **K6 = {e1, e2, a, x, y, w1}** (the K4 that a made, joined to e1, e2).
*j = 2.* Q1 = {e3, w1, w2, q}. At T3 the view e1 has g1, w1, w2, b in P_0, so g2, a, q in P_1 form a K3 whole
component; e2 ~ q from its own view. g2 is unmoved at m1 and adjacent to a, so g2 ~ b (P). {a, g2, q} is
already a whole component at T2 (an arrival after T2 would still be in it at T3), and the view b at T2 has the
neighbours a, g2 in it: b ~ q (J). **K6 = {e1, e2, a, b, g2, q}.** ∎

Remark. In (i), (iv), (v) the third entry is used only through views at T3; the implementer's two-entry control
(`REPORT.md`, (c)) says five of these cases are infeasible without the third entry at all. A proof of Proposition I
that does not mention e3 would be the statement "two mates never enter a K2 club one after the other".

## 3. Pattern III: the last two entrants are mates

S ⊂ P_0 sends e1. R ⊂ P_1 sends e2 at m1 (the second entry) and e3 at m2. By binding e3 ~ b, so
{e1, e2, e3, b} is a K4.

**Proposition III (partial).** Let {e2, e3, c} be the component of e2 at T1. If R is not active between T1 and
m1, **K6 = {e1, b, e2, e3, c, h}**, where h is the arrival at m1.

*Proof.* At T1 the views e1 and b each have the two neighbours e2, e3 in the K3 whole component {e2, e3, c} of
P_1, so e1 ~ c and b ~ c (J). R at m1 is {h, e2, e3, c}. At T2 the component is {e3, c, h}, and the views e1 and
b each have the neighbours e3, c in it: e1 ~ h, b ~ h (J). ∎

This is Cranston–Rabern's joining of a club to an active K4, for the K2 component {e1, b}: it does not use the
exit of b, nor the third entry beyond the edge e3 b.

If R is active once between T1 and m1 (c leaves, h′ arrives; then j = 1 and R at m1 has two moved members):
* p_b = 1: b has exactly 3 neighbours in P_1 and e3 is one, so b joins R at once and e3 is sent: the ping-pong (A),
  K6.
* p_b = 0: **open by hand.** {e1, b, e2, e3, c} is a K5 (c ~ e1, b as above), and c has left for P_0.

For every j, p_b = 1 forces b to be the next arrival at R (otherwise e3 has four neighbours in its own part at
m2). For j = 2, m1 is R's first activation, so the proposition applies.

## 4. What is covered

In the case list of `k2x.py` (189 cases): pattern I, all 36; pattern III, the 49 cases with b → P_1 and the 15
cases with j = 2 and b → P_0; the 16 cases III, j = 1, b → P_0 are covered when R is not activated between T1
and m1 (in particular when R at m1 has an unmoved member besides e2, e3) and open otherwise; pattern II (73) is open by hand. Of the seven cases that engine 1 could
only refute with exchange cuts (§12 of `K2X.md`), I 4, I 8, I 32 are covered here.

## 5. Two static lemmas of Landon Rabern's kind (not used above)

For a vertex-critical graph with χ = Δ an induced d1-choosable subgraph is impossible. With ω ≤ 5:

* **A K4 has at most 3 common neighbours, and they are pairwise non-adjacent.** Two adjacent ones give a K6;
  four independent ones give K4 ∨ E4, which is d1-choosable by Cranston–Rabern, arXiv 1203.5380, Lemma 3.3.
  (Also found by the catalogue: `research/swap/hist/ablate/joins.py`.)
* **A triangle has at most 5 common neighbours**, and five of them induce E5, K2 + E3 or 2K2 + K1.
  *Computed* from the catalogue of d1-AT graphs on at most 9 vertices (all 38 triangle-free graphs H on 6
  vertices: K3 ∨ H contains an induced catalogue graph); one implementation, not checked against the
  classification in the paper.

For K2 ∨ H the catalogue leaves 30 graphs H on 6 vertices and 43 on 7 with ω(H) ≤ 3, so an edge can have many
common neighbours.
