# Lemma 9 for 3-part clubs: Cranston–Rabern read line by line, every kind of partner, and the rules

18 December 2026, night. Status of everything here: **argued by one author (Claude), read by nobody**.
Source: Cranston and Rabern, arXiv 1305.3526v3, the PDF itself (Definitions 1–8, Lemmas 4–9, Theorem 3). The audit of
17 December in `research/swap/SIZE_FIRST.md` went through a summarising reader; this one is first-hand.

Setting: G 9-critical, Δ = 9, ω ≤ 5; size-first (3,3,2) partitions, parts P_0, P_1 (the 3-parts) and P3; the rules
of `research/swap/hist/CANONICAL.md`.

## 1. What the paper proves and where minimality is used

* A partition in their sense has a special vertex v inside its part; minimum means fewest edges inside parts (not
  counting those at v), then v's degree in its own part as small as possible. Our "uncoloured vertex" is their v.
* **Lemma 4.** (1) uses minimality: a vertex of too high degree in the active component is exchanged with v along
  a shortest path, which changes no part size. (2) uses it through the move itself. (3), (4), (5) are degree counts
  and colourings. So under size-first all five parts hold, as the earlier audit said.
* **Lemma 5 (a), (b), (c)** is a statement about a graph split into induced subgraphs whose chromatic numbers add
  up. No partition, no minimality.
* **Lemma 6 (a), (b)** is Lemma 5 applied at one time t to the active part and one other part. Static.
* **Lemma 7** (joined at one time, joined at all times) is one move at a time and Lemma 6(b). We do not need it:
  with ω ≤ 5 every "joined" conclusion below is already a K6 or K7.
* **Lemma 9.** For a sequence in which no vertex moves twice, no two consecutive active components are joined and
  every club sends into at most two parts: every club is active at most 3 times.
* **Theorem 3** takes a longest such sequence, gets an unmoved vertex in the last active component from Lemma 9,
  and builds the clique from clubs joined to it (Lemma 8). Ours is `K6_REDUCTION.md`, Step 3.

Their Definition 1 asks every r_i ≥ 3, and Lemma 9 is about *full* clubs (complete at all times). A K2 club of P3
and its triangles are complete; a path club on 4 or more vertices is not. So a path club is outside their lemmas.

## 2. Their proof of Lemma 9, step by step

A club X is active at a < b < c, it sends v_a at time a and v_b at time b to the same club Y (active at a + 1 and
b + 1), with at most one activation d of X strictly between a and b (put d = b if there is none), and c is the next
activation of X after b. Why the same club: v_b was unmoved at b, so it was in X at time a and is adjacent to v_a;
when it lands in v_a's part, v_a is one of its neighbours there.

| Claim | Statement | What it uses |
| --- | --- | --- |
| 1 | v_b is joined to Y at time d | v_a and v_{b+1} (the vertex that leaves Y at b + 1, unmoved, so an original member) are in Y at time d and adjacent to v_b; Lemma 6(a) at time d |
| 2 | v_a is joined to X at time d | X at time d contains the three other members of X at time a; Lemma 6(b) at time d with u = v_b, v = v_a |
| 3 | v_a is joined to X at time b | Lemma 6(b) at time b |
| 4 | X − v_b (time b + 1) is joined to Y at time c | v_a, v_b ∈ Y; Lemma 6(a) at time c |
| 5 | X is joined to Y at time c | Lemma 6(b) at time c |

Every use of Lemma 6 is at one time, between X (active) and Y. Nothing in the proof looks at any other club, and
nothing compares the partition with another one. Claim 1 needs Y to be active at most once between d and b.

## 3. Proposition L9: no 3-part club is active four times, whatever its partner

Call a **bad event** the fourth activation of a 3-part club, the third entry into a K2 club of P3, or the (L+1)-th
entry into a path club on L ≥ 4 vertices. (With the start convention the first K4 has three unmoved vertices like
every other, so these are exactly the exhaustions.)

**Proposition L9 (argued).** In a sequence that follows the rules, the first bad event is not the fourth activation
of a 3-part club.

*Proof.* Let X ⊂ P_0 be active at t1 < t2 < t3 < t4, t4 the first bad event. X sends at t1, t2, t3, into P_1 or P3.

1. *Two sends go to P_1.* They reach the same club Y ⊂ P_1, and Y has been active at most 3 times. Claims 1–5
   apply word for word: each Lemma 6 is between two clubs of the 3-parts, inside G[P_0 ∪ P_1], which has chromatic
   number 7 because P3 is bipartite. The conclusion is that the K4 of X at time c is joined to the K3 of Y: a K7.
2. *Two sends go to P3.* Let ε be the earlier and m the later. m is adjacent to ε, which stays in P3, so m enters
   ε's component: the same club.
   * *A K2 club Z.* The third entry into Z would be a bad event before t4, so ε = e1 and m = e2 are its first two
     entrants. Run the claims with Lemma 6 replaced by its version for a K2 club (6-S of `K2_CLUB_LEMMA9P.md`
     §4.2, a colouring argument, re-read for this note). Claim 1 is trivial (e2 is adjacent to both vertices of
     the leftover {e1, b}). Claims 2, 3: e1 is joined to X at each activation up to the one that sends e2.
     Claim 4: X − e2 is joined to {e1, e2}. Claim 5 at time c: the arrival at X is adjacent to e1 and e2. So
     X ∪ {e1, e2} is a K6.
   * *A path club on L ≥ 4 vertices.* Under canonical exit its entrants are e, x_1, x_2, … in a forced order
     (`CANONICAL.md` §2). An unmoved mate of an entrant x_i has, at x_i's entry, exactly two P3-neighbours, the
     ends of one path component (Named neighbourhood), so it is adjacent to no inner vertex of that path. Let
     x_i, x_j (i < j) be mates. (1) By Lemma R(b) of `CANONICAL.md` consecutive entrants come from different
     3-parts, so j − i is even; as L is even this removes (0, L−1) and (1, L). (2) For j − i even and at least 2:
     if j < L, x_j is adjacent to c_{j+1}, an inner vertex of the path x_i entered (for i = 0 because
     3 ≤ j+1 ≤ L−1; for i ≥ 1 because that path has the ends x_{i−1} and c_{i+1}); if j = L and i ≥ 2, x_L is
     adjacent to e, again inner. Only (0, L) is left. (The first version of this bullet used the inner-vertex
     reason alone, which fails for (0, L−1) and (1, L); a correction used parity alone, which fails for (0, 2) and
     the like. Both steps are needed: referee reports 6, T N3 and L9 finding 1.) So two mates among the entrants
     are e and x_L: the second send is the exhausting entry, a bad event before t4. ∎

**Two corollaries used by the K2 computation.**
* (D4) If one K4 club sends both e1 and e2 into a K2 club, it is never active again (K6 at its next activation).
* The three entrants of a K2 club do not all come from one club.

What this replaces: `[L9-3part]` of the K2 note, whose status was "line-by-line rewrite pending", and the caveat
that a path-club partner had no version of Lemma 6. The path-club case rests on Theorem T′ only through the order
of bad events, not through its proof.

## 4. The start convention

Their first active component has four unmoved vertices, the special vertex among them. Our convention declares
that vertex moved. This only removes moves from the sequences considered: every lemma above is about all sequences
(or all partitions), so nothing has to be re-proved. Existence: the first uncoloured vertex has at least 3, 3, 2
neighbours in the three parts and degree at most 9, so it has exactly 3 in one of the 3-parts. The K2 computation
of 9 November allowed any start, so it covers this one.

## 5. The rules can be followed together

| Active component | Rule | Why a move exists |
| --- | --- | --- |
| K4 in a 3-part | S3F: if an unmoved member has exactly 3 neighbours in the other 3-part, one such moves there | — |
| K4, S3F fails | every unmoved member has profile (3, 4, 2) and one move, into P3; choose by target: a K2 component that is not exhausted by the entry, then a long path that is not, then (forced) an exhausting entry | Lemma 4(2) |
| triangle of P3 | any unmoved vertex, to a 3-part where it has exactly 3 neighbours | profile (3,3), (3,4) or (4,3) |
| odd cycle of length ≥ 5 | canonical exit: an unmoved cycle-neighbour of the latest entrant; at a fresh cycle, rule C′ picks the end | invariant below |

The rules apply to different active components, or are nested priorities, so they never contradict each other.
*Invariant for canonical exit:* a path component that has never been entered consists of unmoved vertices (a vertex
that moves into P3 enters a component). After e enters, both cycle-neighbours of e are unmoved; after the j-th
refill the cycle is e x_1 … x_j c_{j+1} … c_L and x_j has exactly one unmoved cycle-neighbour, c_{j+1}, until the
club is exhausted. So the rule always has a vertex to move while the cycle has an unmoved vertex.
*Legality:* a move is never blocked. If two consecutive active components were joined, the table of
`K6_REDUCTION.md` §4(b) gives K6, K7 or a reducible subgraph.
So a sequence that follows all the rules exists and continues until a bad event.

## 6. What changes in the chain to K6

Step 2 of `STOCKTAKE_2026-12-18.md` (3-part clubs) is now: argued, against the paper's own text, for all three
kinds of partner, in the form "not the first bad event". Steps 3 and 4 have to be read in the same form: a K2 club
(a path club) is not the first to be exhausted. Theorem T′ is of that form. The K2 lemma with long cycles present
is still open; see `research/swap/hist/K2X.md`.

## 7. Referee report (agent, 2026-12-19; `../research/swap/agents/referee/REPORT6_L9.md`)

An agent that had not seen the work read the paper's section 2 first-hand and this note line by line. It could not
break: Lemma 4 under size-first (minimality enters only through exchanges that keep |P3|); that r_i ≥ 3 is unused
in Lemma 5(a), 5(b) and 6; Proposition L9 for each partner (K7, K6, exhausting entry); D4 and the 000 corollary
(re-derived); the start convention and the compatibility of the rules; Lemma λ; departed originals; tie closure
and virtual moves as the code applies them; Lemma 6(a). Corrections made on its account: the path-club bullet of
§3 (above); `K2X.md` §8(d) (a departed original can be in P3 at R's second send: the statement is now restricted
as the code already was; GF follows from degree counting and adds nothing); `K2X.md` §8(a), §9(g) (only facts that
depend on the partition alone carry over to a tie partition or after a virtual move). Notes not acted on: in §2
"Claim 1 needs Y to be active at most once" is stronger than needed, and so is "a move is never blocked" in §5.
Its own test (a (3,2) analogue at Δ = 6) has low power: sequences of at most 3 moves. Not checked by it: the 189
cases, the nogood generalisation in `hist.py`, the splits of `K2X.md` §9, Theorem T′. Status stays "argued".
