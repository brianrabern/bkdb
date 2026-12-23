# K2 clubs by hand: a K2 component is joined to a K4

2026-12-19/20. **Status: argued by the author (the model that wrote the rest of this repository) in one sitting;
read by nobody.** The two constraint engines (`research/swap/hist/k2x.py`, `research/swap/agents/implementer/`)
refute the same cases, which is consistent with the arguments here and is not a check of them.
Appendices A, A′ and B of the implementer's report are used; I re-read them line by line and found no gap.

What this note does: it replaces the 189-case computation of `research/swap/hist/K2X.md` by short
arguments that end in an explicit K6 or a count contradiction. **All three patterns are now argued by hand** (§4 says what that is worth).
The organising statement is §1a: one lemma for all three patterns, and what is left after it.

## 1. Setting and tools

G is 9-critical, Δ = 9, ω ≤ 5; a size-first (3,3,2) partition, parts P_0, P_1 (3-parts) and P3; a rule-following
move sequence; Z = {a, b} is a K2 component of P3 and its exhaustion is the first bad event: e1 enters, a leaves,
e2 enters, b leaves, e3 enters. T1 = {e1, a, b}, T2 = {e1, e2, b}, T3 = {e1, e2, e3} are the three triangles.
Patterns, as in `K2X.md` §1: I (e1, e2 are K4-mates), II (e1, e3), III (e2, e3).

Tools, with where they come from. "View" means: the named vertex is taken as the uncoloured vertex.

* **(V) Views.** Every vertex of an active K4 or triangle can be taken as the uncoloured vertex; the partition is
  again minimum (`research/club-k6-lean/BK/Exchange.lean`, `triangle_exch_b`, `virtual_move0/1`).
* **(C) Counts.** A view u in a triangle has exactly 2 neighbours in P3 and at least 3 and at most 4 in each
  3-part (with at most 2 it could be coloured there; Lemma 4(1), 4(5)); so its degree is 8 or 9 and at least one
  3-part holds exactly 3. If it has exactly 3 in a 3-part, they form a K3 that is a whole component
  (Lemma 4(2)). A member of an active K4 has exactly its three mates as neighbours in its own part.
  A vertex that moves into a 3-part has exactly 3 neighbours there, a K3 whole component.
* **(J) Joining.** A view u that has at most 2 neighbours in a 3-part outside a K3 whole component of that part is
  adjacent to all three of its vertices. (Lemma 6(a), colouring only: `research/club-k6-lean/BK/Lemma6a.lean`, `lemma_6a`.)
  With (C): a view in a triangle with two neighbours in a K3 whole component is adjacent to the third.
* **(P) Profile and Pairing.** An unmoved member of a K4 that sends into P3 has 3 neighbours in its part, 4 in the
  other 3-part and 2 in P3, and the two lie in one component of P3 (S3F fails; `docs/archive/K2_CLUB_LEMMA9P.md` §3.4).
  Consequence (**binding**, `K2X.md` §1): in pattern I, e2 ~ a; in pattern III, e3 ~ b.
* **(D) Club dynamics.** Components of a 3-part that are ever active are K3; they change only by an arrival
  (which makes a K4) followed by the departure of an unmoved member; they never merge; a vertex moves once; before
  the first bad event every active K4 has an unmoved member. The same holds for every component of a 3-part, club
  or not (a vertex leaves a 3-part only from an active K4). So if x has stayed in the part since before v arrived
  and lies in the component of v at a later time, it lay in the component that v joined.
* **(D4)** In pattern I the club R is never active after it has sent e2 (`docs/archive/LEMMA9_AUDIT.md`, corollary D4).
* **(A) Ping-pong.** A club cannot send two members into a K2 component with the vertex that leaves in between
  returning to the club: this gives a K6 (`research/swap/agents/implementer/REPORT.md`, appendix A; argued there
  from (P), (C), (J) used on two partitions that are only colourable, C1 and the start convention).
  Appendix A′ there is the variant for pattern II: if b joins R and e3 is sent at once (b = w1, j = 1), K6.

**Lemma K (K2 ∨ K4).** Let e, e′ be adjacent, both in the triangle at two views t < t′. Let a club C of a 3-part
be a whole component {v, x, y} at t and {v, x, v′} at t′, where v′ arrived in between and y left. If e and e′ are
each adjacent to v and v′, or to v and x, then {e, e′, v, x, y, v′} is a K6.
*Proof.* At t′ the view e has two neighbours in {v, x, v′}, so is adjacent to all three (J). At t it has the two
neighbours v, x in {v, x, y}, so e ~ y. The same for e′. {v, x, y, v′} is the K4 at the arrival of v′. ∎

## 1a. The key: count entrants, look at the club that sends two of them

Cranston–Rabern's Lemma 9 counts the sends of a club and needs three of them; a K2 club is exhausted after two.
Count its entrants instead. Three entrants come from two 3-parts, so two of them are K4-mates (`K2X.md` §1): one
club R sends e at m1 and n at m2 into the club of Z; n enters the K2 component D2 = {e, v}. (Pattern I: e = e1,
n = e2, v = b. Pattern II: e = e1, n = e3, v = e2. Pattern III: e = e2, n = e3, v = e1.)
The K2 lemma is the statement that no club does this.

**Lemma S (a witness at the second send).** If the K4 that sends n has a member g ≠ n that has never moved, then
D2 ∨ (that K4) is a K6.

*Proof.* g, n and e are the three original vertices of R, so m1 is R's first activation, R at m1 is {e, n, g, r}
with r the arrival, R is not active between m1 and m2, and R at m2 is {n, g, r, w} with w the arrival.
(1) At m2, g is an unmoved member of a K4 that sends into P3, so its two P3-neighbours then lie in one component
(P). One is e (its mate at m1, in P3 since). So the other is v: **g ~ v**. Also n ~ v, since n enters {e, v}.
(2) Between m1 and m2 the set {n, g, r} is a K3 whole component of R's part, and v is in a triangle at some moment
in between (T1 in pattern I, T2 in patterns II and III). That view has the neighbours n, g in the K3: v ~ r (J).
(3) After n has entered, {g, r, w} is a K3 whole component and e, v are views of the triangle {n, e, v}.
v ~ g, r gives v ~ w; e ~ g, r gives e ~ w (J).
So e and v are adjacent to all of n, g, r, w. ∎

No exit, no coincidence and no pattern is used. Checked for consistency in the second implementation
(`research/swap/agents/implementer/oracle/lemmaS.py`): in all 78 of its cases with j = 1, with "g2 unmoved at m2"
added and the clause "no K6" removed, either the six vertices are forced to be a clique (11 cases), or the
hypothesis is already infeasible with its stage 2 facts (57), or the case makes g2 moved (10); in no case is
the hypothesis satisfiable with a non-edge among the six. This cannot confirm the proof, only fail to refute it.

**What is left: the extremal club.** If Lemma S does not apply, n is the only unmoved member of the K4 that sends
it: m2 is R's third activation, R has made three sends, e, n and one more vertex x, and
* **X1:** x = o left before m1 (R at m1 has two arrivals g′, g; j = 1), or
* **X2:** x = g2 left between m1 and m2 (j = 2).

This is the extremal case of Cranston–Rabern's Lemma 9 (a club at its last allowed activation), which is also
where every path-club survivor sat (`docs/STATUS.md`, 2026-12-11). In X1, o is one of the four neighbours of e and
of n in the other 3-part at m1 (it is adjacent to both, has moved, and is not in P3, where both have only their
paired neighbours).

**Lemma X (the departed original and the next arrival in one club).** In X1, if o and the arrival w at m2 lie in
one K3 whole component C of the other 3-part at m1, then {e, n, g′} ∨ C is a K6.
*Proof.* e ~ o, n ~ o (originals), g′ ~ o (the K4 at R's first activation); n ~ w, g′ ~ w (the K4 at m2), e ~ w
(after n has entered, the view e has g, g′ in the K3 whole component {g, g′, w}: (J)). e, n, g′ are views of the K4 at m1 with at most 4 neighbours in that part, two of them in C: each is
adjacent to all of C (J). ∎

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
So for j = 1 and p_a = 1: Q1 = {e3, w1, x, y}; e2 ~ w1 as well (K4 at m2).

**Proposition I.** In pattern I, G contains a K6 or the club R is active again after sending e2. So pattern I
does not occur.

*Proof.* p_a, p_b are the parts a, b move to. R′ is R at m2 minus e2; by (D4) its vertices stay in P_0.

**Binding at the exit** (the implementer's appendix B). If p_a = 0, then a joins R at once, a = w1: a moves into
P_0 with a K3 whole component as neighbourhood (C); e2 is in P_0, unmoved and adjacent to a, and its component is
R minus e1. So "a goes to P_0 but not into R" is empty.

**(i) p_a = p_b = 1.** b moves into P_1 with exactly 3 neighbours, a K3 whole component (C); a ∈ P_1, a ~ b, so
it is a's component: the K4 is {b, a, z, c}; an unmoved one of z, c leaves, say c. At T3 the component of a is
{a, b, z′}, where z′ = z or a later arrival that replaced z. The view e1 at T3 is adjacent to a, b, hence to z′
(J). Every neighbour of e1 that is in P_1 at T3 was in P_1 at T2 (a member of Q1, or g2 which left R before m2),
so z′ = z. Lemma K with t = T2, t′ = T3, v = a, x = z, y = c, v′ = b (e2 ~ a, b by binding):
**K6 = {e1, e2, a, b, z, c}.** Neither e3 nor j is used.

**(ii) p_a = p_b = 0.** a ∈ R′. b moves right after m2 into P_0 with a K3 whole component as neighbourhood and
is adjacent to a, so it joins R′: R is active again, against (D4).

**(iii) p_a = 0, p_b = 1.**
*j = 1:* a returned to R and e2 was sent at once: the ping-pong (A), K6.
*j = 2:* the K4 at the activation in between is {a, e2, g1, g2}; g2 leaves, and is in P_1 at T2 (it is a
neighbour of e1 and not in P3). g2 is unmoved at m1 and adjacent to a, so by (P) g2 ~ b. b joins the component
of g2, a K3 {g2, t, t′}; say t′ leaves. At T3 the component is {b, g2, z′} and e1 ~ z′ (J), z′ ∈ Q1, so z′ = t
was there at T2. Lemma K with v = g2, x = t, y = t′, v′ = b: **K6 = {e1, e2, b, g2, t, t′}.**

**(iv) p_a = 1, p_b = 0.** b is not in R′ (D4), and a is not an arrival at R.
*j = 1.* Q1 = {e3, w1, x, y}. At T3 the view e1 has g1, g2, w1, b in P_0, so a, x, y in P_1 form a K3 whole
component; the same for e2, so e2 ~ x, y. By (D), a joined a club {x, y, c} and c left at once. The view e1 at
T1 has x, y in that K3 and two more neighbours in P_1, so e1 ~ c (J): c ∈ {w1, e3}. c leaves right after T1 and
e3 does not move before T2, so c = w1. **K6 = {e1, e2, a, x, y, w1}** (the K4 that a made, joined to e1, e2).
*j = 2.* Q1 = {e3, w1, w2, q}. At T3 the view e1 has g1, w1, w2, b in P_0, so g2, a, q in P_1 form a K3 whole
component; e2 ~ q from its own view. g2 is unmoved at m1 and adjacent to a, so g2 ~ b (P). {a, g2, q} is
already a whole component at T2 (an arrival after T2 would still be in it at T3), and the view b at T2 has the
neighbours a, g2 in it: b ~ q (J). **K6 = {e1, e2, a, b, g2, q}.** ∎

Correction, same day: the first version of this proof had a fifth case, "p_a = 0 and a not an arrival at R",
with a count contradiction and two more K6s. That case is empty by Binding at the exit; the implementer's final
report pointed this out.

Remark. In (i), (iii), (iv) the third entry is used only through views at T3; the implementer's two-entry
control (`REPORT.md`, (c)) is infeasible in all 14 pattern-I cases it tried, with its stage 3 facts. A proof of Proposition I
that does not mention e3 would be the statement "two mates never enter a K2 club one after the other".

## 3. Pattern III: the last two entrants are mates

S ⊂ P_0 sends e1. R ⊂ P_1 sends e2 at m1 (the second entry) and e3 at m2. By binding e3 ~ b, so
{e1, e2, e3, b} is a K4.

**Proposition III.** Let {e2, e3, c} be the component of e2 at T1. If R is not active between T1 and
m1, **K6 = {e1, b, e2, e3, c, h}**, where h is the arrival at m1.

*Proof.* At T1 the views e1 and b each have the two neighbours e2, e3 in the K3 whole component {e2, e3, c} of
P_1, so e1 ~ c and b ~ c (J). R at m1 is {h, e2, e3, c}. At T2 the component is {e3, c, h}, and the views e1 and
b each have the neighbours e3, c in it: e1 ~ h, b ~ h (J). ∎

This is Cranston–Rabern's joining of a club to an active K4, for the K2 component {e1, b}: it does not use the
exit of b, nor the third entry beyond the edge e3 b.

If R is active once between T1 and m1 (c leaves, h′ arrives; then j = 1 and R at m1 has two moved members):
* p_b = 1: b has exactly 3 neighbours in P_1 and e3 is one, so b joins R at once and e3 is sent: the ping-pong (A),
  K6.
* p_b = 0: {e1, b, e2, e3, c} is a K5 (c ~ e1, b as above), and c has left for P_0. Done in §3a.

For every j, p_b = 1 forces b to be the next arrival at R (otherwise e3 has four neighbours in its own part at
m2). For j = 2, m1 is R's first activation, so the proposition applies.

## 3a. Pattern III, the sub-family left open above

R is active once between T1 and m1: c leaves (it is the departed original o of X1), then m1, then m2, and b moves
to P_0, the part of S. From §3: c ~ e1 and c ~ b. c cannot enter P3 (its P3-neighbours e1, b are one component,
so it would be the second entrant), so it moves to P_0. b moves into P_0 with a K3 whole component as
neighbourhood, and c is in P_0 and adjacent to b: b joins the club of c. At T3 that club is {c, b, z′}. The views
e1, e2, e3 of T3 are each adjacent to c (e2, e3 are its original mates) and to b (e3 by binding), so each is
adjacent to z′ (J). **K6 = {e1, e2, e3} ∨ {c, b, z′}**: the exhausted triangle joined to a K3 club.
So pattern III does not occur.

## 3b. Pattern II with j = 1: the ledger of e1

R ⊂ P_0 sends e1 at m1 and e3 at m2 and is not active in between; S ⊂ P_1 sends e2. R at m1 is {e1, e3, g1, g2},
at m2 {e3, g1, g2, w1}. N(e1) = {e3, g1, g2} ∪ {e2, q1, q2, q3} ∪ {a, b}, the q's in P_1 at m1.
e1 is a view at T1, T2, T3, each time with 2 neighbours in P3 and (3,4) or (4,3) in the 3-parts: its **ledger**.
A q never enters P3. At T3, e1 ~ w1 (J, from g1, g2), so w1 is a q, a or b.
a ≠ w1: otherwise R would be active right after T1 and would have to send e3 before e2 has entered.
If b = w1: K6 by appendix A′ of the implementer's report. So let w1 = q1; it arrives at R after T2.
If R at m2 has an unmoved member besides e3: Lemma S. Otherwise X1, with o ∈ {q1, q2, q3} moved.

**(0,0).** At T3, e1 has g1, g2, q1, a, b in P_0: five. Impossible.

**(0,1).** At T2: e3, g1, g2, a in P_0, so {q1, q2, q3} is a K3 whole component C of P_1 (C). At T3: g1, g2, q1, a
in P_0 and {b, q2, q3} a K3 whole component. So b joined C and q1 left it for R, unmoved; hence o ∈ {q2, q3}, and
C was already this component at m1 (its members were in P_1 then and none arrived since). o and w1 = q1 are in
C: Lemma X. **K6 = {e1, e3, g′} ∨ {q1, q2, q3}.**

**(1,0).** At T3: g1, g2, q1, b in P_0, so {a, q2, q3} is a K3 whole component of P_1. By (D), a joined a club
{q2, q3, c0} and c0 left at once; the view e1 at T1 has q2, q3 in it and two more neighbours in P_1, so e1 ~ c0
(J), c0 ∈ {e2, q1}; q1 does not move before T2, so c0 = e2: S is {a, e2, q2, q3}. In X1, o ∈ {q2, q3}. The view
e3 at m1 has e2 and o in the K3 whole component {e2, q2, q3}: e3 ~ q2, q3 (J). At T3, e3 has exactly g1, g2, q1
in P_0 (its mates in the K4 at m2, a whole component; nothing has moved since), so its four neighbours in P_1 are q2, q3 and its two paired neighbours p, p′ of m1, which have both moved
there. {a, q2, q3} is a K3 whole component with two neighbours of the view e3 and only p, p′ outside: e3 ~ a (J).
a was in P3 at m1, so a ∈ {p, p′} and the other is b (same component); but b is in P_0. Impossible.

**(1,1).** b joins the component of a: K4 {b, a, z, c}, c leaves. At T3 the component is {a, b, z′}; e1 ~ z′ (J),
z′ is a q that has been in P_1 since m1 (it may be o, which moved there before m1), so z′ = z = q2, say. At T2 the view e1 has a, q2 in {a, q2, c}: e1 ~ c, c ∈ {q1, q3}.
a joined {q2, c, c0} right after T1 and c0 left; at T1 the view e1 has q2, c in it: e1 ~ c0.
* c = q3: c0 ∈ {e2, q1}, and q1 does not move before T2: c0 = e2, S = {a, e2, q2, q3}.
  **K6 = {e1, e2} ∨ {b, a, q2, q3}** (the K4 that b makes).
* c = q1, c0 = e2: S = {a, e2, q1, q2}. **K6 = {e1, e2} ∨ {b, a, q1, q2}.**
* c = q1, c0 = q3: {q1, q2, q3} is a K3 whole component at m1; q1, q3 leave it unmoved, so in X1 o = q2, and
  w1 = q1 is in it too: Lemma X, **K6 = {e1, e3, g′} ∨ {q1, q2, q3}.** Otherwise Lemma S. ∎

## 3c. Pattern II with j = 2 (X2)

R at m1 is {e1, e3, r, g2} with r the arrival and e3, g2 unmoved (both witnesses, each with its two P3-neighbours
in one component). w1 arrives at the activation A2 in between and g2 leaves, into P_1, joining a club there. (It is g2 and not e3 that
leaves at A2: e3's one move is its entry. Into P3, g2 would enter the component of e1, since e1 is one of its
P3-neighbours; but the entrants after e1 are e2, which is in P_1, and e3.) w2 arrives at m2. A2 is before or after T2.
N(e1) = {e3, r, g2} ∪ {e2, q1, q2, q3} ∪ {a, b}; k is the number of q's that have moved to P_0 (never into P3).
R′ = {r, w1, w2} at T3.

Tools for this section.

**Lemma S′ (two witnesses at the first send).** Let u, u′ be two members of R at m1 other than the mate e that is
sent, both unmoved, and let D1 = {d, d′} be the K2 component e enters. If each of u, u′ has a neighbour in D1,
then D1 ∨ (R at m1) is a K6.
*Proof.* By (P) the two P3-neighbours of u lie in one component, and D1 is a whole component: u ~ d, d′; the same
for u′. In the triangle {e, d, d′} the views d, d′ have u, u′ in the K3 whole component left by e, so they are
adjacent to its third vertex (J), and to e. ∎

**(F6)** If a or b has two neighbours among e3, r, g2, then K6. (At T1 these three are a K3 whole component and
a, b are views: two neighbours give all three (J); then e3 and g2 both have a neighbour in Z: Lemma S′.)
In particular **a and b are not arrivals at R** (an arrival is adjacent to e3 and r), or K6.

**(G)** If g2 is adjacent to a or b, it is adjacent to both (P), and then neither may sit in P_0 outside R while
g2 is still in R: at A2 the K4-member g2 has exactly its three mates as neighbours in P_0.

**(6-S(b))** `docs/archive/K2_CLUB_LEMMA9P.md` §4.2, a colouring argument: if u in the active K4 is adjacent to both
vertices of a K2 component {v, v′} of P3 and v is adjacent to two other vertices of the K4, then v is adjacent
to the fourth. **Arrivals for pattern II:** if A2 is after T2, take u = e3, {v, v′} = {e1, e2}: e1 ~ w1; then
e1 ~ w2 at T3 (J).

**Lemma X2.** If w1 and w2 lie in one K3 whole component C of P_1 at m1 and e1 is adjacent to both, then
{e1, e3, r} ∨ C is a K6. (e3 ~ w1, w2 and r ~ w1, w2 from the K4s at A2 and m2; e1, e3, r are views at m1 with two
neighbours in C: (J).)

**(b-ledger)** b is a view at T1 and T2. At T1 it has e1, a in P3 and e2 in P_1; when b ~ g2 (shown before each
use), g2 is in P_0. By (C) one 3-part holds exactly three neighbours of b at T1. The ledgers below are written for
d(b) = 9; with d(b) = 8 both parts hold exactly three, and the branch "P_0 has exactly three" applies.

From now on a and b are not arrivals at R, by (F6).

**(0,0).** b joins the club of a (it moves into P_0 next to a). At T3, e1 has r, a, b and k q's in P_0, k ≤ 1;
k = 0 would make {r, a, b} a K3 whole component, so a ∈ R: no. So k = 1, and the component of a is {a, b, z′}
with e1 ~ z′ (J), z′ ≠ r: z′ = q1, which has moved into the club of a.
* A2 after T2: e1 ~ w1, w2 (Arrivals), so e1 has r, w1, w2, a, b in P_0: five. Impossible.
* A2 before T2: at T2, e1 has e3, r, a and the q's that have moved; with none, {e3, r, a} is a K3 whole component,
  a ∈ R: no. So q1 is already in the club of a at T2, which is then {a, q1, α} with α an original member
  (a and q1 are arrivals; a third arrival before b would make b's arrival a fourth activation, an earlier bad event).
  The view e1 has a, q1 in it and e3, r outside: e1 ~ α (J). But α was in P_0 at m1 and is none of e3, r, g2.
  Impossible.

**(0,1).** a sits in P_0 outside R from T1 on. At T3, e1 has r, a and k q's in P_0, k ∈ {1, 2}, and g2, b and
the other q's in P_1; k = 1 would make {r, a, q} a K3 whole component, a ∈ R: no. So k = 2 and {g2, b, q} is a
K3 whole component: g2 ~ b, hence g2 ~ a, against (G).

**(1,0).** At T3, e1 has r, b and k q's in P_0 and a, g2 and the others in P_1, k ∈ {1, 2}; k = 1 would make
{r, b, q} a K3 whole component, b ∈ R: no. So k = 2 and {a, g2, q3} is a K3 whole component of P_1.
g2 ~ a, so g2 ~ b (P); by (G), b moves after A2: A2 is before T2. Then {a, g2, q3} is already this component at
T2 (g2 arrived right after A2, q3 has been in P_1 since m1, a later arrival would still be there). The view b at T2 has a, g2
in it: b ~ q3 (J). b moves to P_0, so at T2 it has exactly three neighbours there, y1, y2, y3, a K3 whole
component, and a, g2, q3 and at most one more, β, in P_1.
At T1 (b-ledger): the neighbours of b outside P3 are g2, e2, q3, β and the y's, with g2 in P_0 and e2, q3 in P_1,
at most 4 on each side, and exactly 3 on a side means a K3 whole component. If P_0 gets exactly three, they are
g2 and two more forming the component of g2, which is {e3, r, g2}: b ~ e3, r, K6 by (F6). Otherwise P_1 gets
exactly three, e2, q3 and one more: **e2 and q3 are in one club at T1.** That club is the one a joins (q3 has been in P_1 since m1
and is in the component of a later). If e2 left it when a arrived, T2 would follow at once, before A2: no.
So the other member left, then g2 arrived and e2 was sent: S is {g2, a, q3, e2}.
**K6 = {e1, e2, b} ∨ {a, g2, q3}**: the triangle T2 joined to a K3 club.
(e1 ~ a, g2, q3: its neighbours in P_1 at T3. e2 ~ a, g2, q3: the K4 S. b ~ a; b ~ g2; b ~ q3.)

**(1,1).** b joins the club of a: K4 {b, a, z, c}, c leaves. At T3, e1 has r and k q's in P_0 and g2, a, b and the
others in P_1, so k ∈ {2, 3}; if k = 2, {r, q1, q2} is a K3 whole component, so {q1, q2} = {w1, w2}. The component
of a at T3 is {a, b, z′} and e1 ~ z′ (J): z′ is g2 or the q left in P_1.

*z′ = q3* (so k = 2). q3 has been in P_1 since m1, so z = q3. At T2 the view e1 has a, q3 in {a, q3, c}: e1 ~ c (J); c is
unmoved, so c is q1 or q2, say c = q_c, and it goes to R when it leaves. a joined {q3, q_c, c0} and c0 left at
once; at T1 the view e1 has q3, q_c in it: e1 ~ c0, so c0 is e2 or the other q.
* c0 = e2: S = {a, q3, q_c, e2}. **K6 = {e1, e2} ∨ {b, a, q3, q_c}.**
* c0 the other q: {q1, q2, q3} is a K3 whole component at m1 containing w1 and w2. Lemma X2:
  **K6 = {e1, e3, r} ∨ {q1, q2, q3}.**

*z′ = g2.* g2 ~ a, b. The club of a receives a, then g2 and b.
* A2 before T2: at T2 the component of a is {a, g2, α}, α an original member; b joins it. The view e1 at T2
  has a, g2 in it: e1 ~ α. b-ledger at T1: the neighbours of b outside P3 are g2 in P_0, e2 and α in P_1, and
  those it has in P_0 at T2. Exactly three in P_0 means the component of g2: b ~ e3, r, K6 by (F6). Otherwise
  exactly three in P_1: **e2 and α are in one club at T1**, the one a joins. As in (1,0), e2 cannot leave when
  a arrives; g2 arrives next and e2 is sent: S = {g2, a, α, e2}. **K6 = {e1, e2} ∨ {b, a, g2, α}.**
* A2 after T2: at T2 the component of a is {a, α, α′}, originals; b joins it, and b ~ g2, which is still in R.
  b-ledger at T1: g2 in P_0; e2, α, α′ in P_1; three more that are in P_0 at T2. P_1 cannot take a fifth, so
  either P_0 has exactly three, the component of g2, K6 by (F6); or P_1 is exactly {e2, α, α′}, a K3 whole
  component: e2 is the member that left when a arrived, S = {a, α, α′, e2}.
  If e1 is adjacent to α or α′, it is adjacent to both (J at T1, with e2):
  **K6 = {e1, e2} ∨ {b, a, α, α′}.**
  If not: at T2, e1 has e3, r, g2 in P_0 and a in P_1, and a is its only neighbour in the component of a; a q in
  P_0 would leave exactly {a, q, q′} in P_1, a K3 whole component, which is not the component of a. So
  q1, q2, q3 are in P_1, and three of the four neighbours a, q1, q2, q3 lie in one component (Lemma 5(a)): the
  q's. By Arrivals w1, w2 are q's, so that component is a club: {q1, q2, q3}, containing w1 and w2. Lemma X2:
  **K6 = {e1, e3, r} ∨ {q1, q2, q3}.** ∎

Consistency tests in the second implementation (`oracle/x2checks.py`, 58 cases, K6 clause removed): (F6) never
satisfiable against (116 tests); Lemma S′ forced in 6 cases, hypothesis infeasible in 52.

## 4. What is covered

Every case: patterns I, II, III, both for R at its second activation (Lemma S) and at its third (§2, §3, §3a
to §3c). The argument uses no case list. (For the record: `k2x.py` lists 189 cases, the second implementation 191; `K2X.md` §12(b) compares the two lists by program and finds none missing; that comparison was made by the author.) **So this note is a complete hand argument for
"no K2 club is the first to be exhausted"**, given its inputs: Lemma 4 under size-first, Lemma 5(a), Lemma 6(a),
Pairing, 6-S(b), D4 (which comes from Proposition L9), the start convention, and the reduction to mates.

What it is worth. It was written in one day by one author, the same that wrote the engines, and nobody has read
it. The extremal part is a case analysis by exits with nested sub-cases; one empty case has already been found
in an earlier version. The two engines refute every case, the tools were tested against the second one and not
refuted, but no test checks that the cases listed here are all the cases, and none checks a line of the proofs.
It should be read as a detailed claim, not as a proof.

`docs/archive/SENDER.md` §3 has shorter, exit-free arguments for part of the extremal case (Corollary U: X2 when e is
adjacent to the arrival in between, which covers all of X2 for patterns I and III; X1 when the first arrival is
homed at t0), and puts this note next to the path-club proof.

Lemma S makes parts of §2 and §3 redundant (every case there in which the K4 at m2 has an unmoved member besides
the mate); they are kept because they were written first and give different K6s.

## 5. Two static lemmas of Landon Rabern's kind (not used above; known)

For a vertex-critical graph with χ = Δ an induced d1-choosable subgraph is impossible. With ω ≤ 5, by the
classification of d1-choosable joins in Cranston–Rabern, arXiv 1203.5380 (see `docs/LITERATURE.md` §3):

* **A K4 has at most 3 common neighbours, and they are pairwise non-adjacent** (their Lemma 3.3).
* **A triangle has at most 5 common neighbours** (their Lemma 3.10, which also restricts five of them further
  than the catalogue computation in `research/swap/hist/ablate/joins.py` does).
