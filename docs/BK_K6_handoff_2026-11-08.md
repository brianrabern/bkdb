> Copy of BK_K6_handoff.md (2026-11-08) from ~/Downloads. Superseded by docs/STATUS.md for status; kept for the step-by-step K6 log and Section 6 (bounded-window search).

# Handoff: Borodin–Kostochka at Δ = 9, the K6 target

Brian Rabern, research log as of 2026-11-08. Upload this file, plus `claims.json` and `bk_code.tgz` if available, to continue.

---

## 0. How to use this document

- **Status words are used strictly.** *Proved* = written proof checked at least once. *Argued* = hand argument, not independently checked. *Computed* = machine result with code. *Open* = not done.
- **Every item marked *argued* must be re-checked before anyone outside sees it.**
- **The immediate task is Section 6:** the bounded-window search that finishes the re-entry lemma.

---

## 1. Big picture and what was learned

**Goal.** Make real progress on the Borodin–Kostochka conjecture (BK) at Δ = 9: χ = Δ = 9 ⇒ K9.

**Routes that are dead or deprioritised:**
- **Descent route (BK ⇐ D7 + Lift_B).** D7 says every 7-critical graph with Δ ≤ 7 and no K7 contains K3∨E5.
  - D7 implies that M7,1 and M7,2 are the only 7-mules. This follows from Cranston–Rabern, arXiv 1203.5380, Lemma 2.16: the only k-mules containing K3∨E_{k−3} are M7,1, M7,2 and M8.
  - So D7 is a classification problem at Δ = 7, where counterexamples exist (Catlin's examples). It is not easier than BK. Route abandoned.
- **Lemma B (one degree-9 vertex, the rest of degree ≤ 8; 8-critical).**
  - For α ≤ 3 it is a finite check.
  - Done: n = 15, n = 20 partially, n = 21–30 all UNSAT.
  - n = 16 ran on the iMac (about 221/327 when last checked), but it feeds the abandoned route. Low priority.

**Banked result** (computer-assisted, close to rigorous):
- **Theorem.** The only 7-mules with independence number ≤ 3 are M7,1 and M7,2.
  - α ≤ 2: exhaustive via nauty plus SAT. The only graph is C13 = M7,2.
  - α = 3: the original search finished n = 13–24, all UNSAT (Turán bound n ≤ 24).
  - An independently written re-check (`ga.py`, Glucose solver, works in G directly) confirmed n = 13, 14, 15. n = 16 reached 31/94, and n = 17–24 are not yet re-checked.
  - The statement follows via Lemma 2.16.
  - This is a short-paper result once the re-check is done.
- **α = 4 extension.** Turán plus Andrásfai–Erdős–Sós give n ≤ 29. For n ≥ 25, χ ≥ 7 is automatic. n = 29 is at 16/21 patterns; 5 hard patterns remain. n = 14–24 is infeasible by brute force (about 1–10k patterns per n, each over 150 s).

**Current main target: K6 at Δ = 9.**
- The statement: χ = Δ = 9 ⇒ K6. Equivalently, no 9-critical graph with Δ = 9 has ω ≤ 5.
- **Novelty.** The best known at Δ = 9 is K5 (Borodin–Kostochka 1977; confirmed by Galindo–McDonald, arXiv 2408.12693). Mozhan's ⌊(2Δ+1)/3⌋ bound would give 6 but needs Δ ≥ 10. Cranston–Rabern give K_{Δ−3} only for Δ ≥ 13.
- **Why Δ = 9 is the gap.** Mozhan/Cranston–Rabern partitions use parts with r_i ∈ {3, 4} summing to Δ − 1. At Δ = 9 the only option is (4,4), giving K5. K6 needs (3,3,2), and a bipartite part (r = 2) breaks their club argument.

---

## 2. Setting and notation

Following Cranston–Rabern, "Graphs with χ = Δ have big cliques", arXiv 1305.3526, Section 2.

- G is 9-critical, Δ(G) = 9, ω(G) ≤ 5. We seek K6 or a contradiction.
- **Partition.** A minimum (r1, r2, r3)-partition with r = (3,3,2): parts P1, P2 (the "3-parts") and P3 (the "bipartite part"). There is a distinguished part j and vertex v with χ(G[P_i]) = r_i for i ≠ j and χ(G[P_j] − v) ≤ r_j. It minimises σ (edges inside parts, excluding v), then d_{P_j}(v) − r_j.
- **Active component** A(P): the component of G[P_j] containing v.
- **Move.** u ∈ A(P) and i ≠ j with d_{P_i}(u) = r_i; move u into P_i. The new partition is again minimum.
- **Clubs.** A club follows a component through a move sequence. It is **full** if it is complete with size ≥ r at all times.
- **Rules for a maximal sequence.** Each vertex moves at most once, and consecutive active components are not joined. With s = 3 parts, spread ≤ 2 is automatic.
- **Lemmas cited from Cranston–Rabern:**
  - **4(1):** the active component is K_{r+1}. For r = 2 it can also be an odd cycle (by Brooks).
  - **4(2):** a move creates a K_{r_i+1} component, or a K3 or odd cycle in P3.
  - **4(4)** and **4(5):** for u in the active component, d_{P_i}(u) ≤ r_i + 1.
  - **5(a):** each vertex u of the active component has, for each other part i, ≥ r_i neighbours in one component of P_i with χ = r_i.
  - **6(a):** u in the active component R with ≥ 2 neighbours in a full club S is joined to S.
  - **6(b):** if moreover v ∈ S has ≥ 2 neighbours in R − u, then v is joined to R.
  - **Lemma 9:** each club is active at most 3 times, given spread ≤ 2.
- **Neighbour split ("profile")** of a vertex: (own part, other 3-part, P3).

---

## 3. Reduction to K6 (all **argued**)

**Step 1 (Rabern, arXiv 1202.5855, Thm 2.1, with r = (3,3,2), d = 8).** Outcome (1) always contains K6. Outcome (2) is described below. Not otherwise used.
- Outcome (1) gives cliques F1, F2, F3 of sizes 4, 3, 2 plus ≥ 4 universal vertices; F1 together with the universal vertices outside it is a clique of size ≥ 6.
- Outcome (2): K4 obstructions have ≥ 3 vertices of degree 9; on an odd-cycle obstruction the degree-8 vertices are pairwise non-adjacent.

**Step 2 (what transfers):**
- (a) Cranston–Rabern's Lemma 8 (transitivity) is not needed. The final active component plus one joined club gives a clique of size ≥ 6.
- (b) Under ω ≤ 5, joinedness never blocks a move:
  - K4 → K4: blocking would give K7.
  - K4 → triangle in P3: K6.
  - K4 → long odd cycle in P3: a vertex of the K4 would get ≥ 4 neighbours in P3, contradicting 4(5).
  - triangle in P3 → K4: K6.
  - long odd cycle → K4: an induced K3∨P4, which is d1-choosable (Cranston–Rabern Lemma 3.10; also P7⁴), impossible in a critical graph with Δ = 9.
- (c) With moves restricted to P1 and P2, Lemmas 4–7 and 9 apply verbatim on H = G[P1 ∪ P2].

**Step 3 (terminal analysis).** If the final active component has an unmoved vertex, we get K6 or a contradiction.
- **Profiles.** An unmoved x in an active K4 has split (3, {3,4}, {2,3}): smaller values 8-colour G, larger ones violate 4(5).
- If x has 3 neighbours in the other 3-part, it can move there.
- Otherwise its split is (3,4,2) and d(x) = 9. Moving x into P3 must close an odd cycle, otherwise G is 8-colourable.
  - If the cycle has length ≥ 5, the move is legal.
  - If it is a triangle x + D, a block means K6.
- Active triangle in P3: a blocked move gives K6.
- Active long odd cycle in P3: a blocked move gives an induced K3∨P4.

**Correction (recorded).** Vertices of P3 outside the active component can have P3-degree 3: a vertex with split (3,3,3) can move without changing σ. So P3 need not be a union of paths and even cycles. Nothing downstream uses that claim.

**Consequence.** The process stops only when the active component consists entirely of moved vertices. K6 follows from:

> **Lemma 9′.** No club is exhausted. Equivalently:
> - no 3-part club is activated 4 times;
> - no K2 club of P3 is activated 3 times;
> - no path club of P3 on s vertices is activated s + 1 times.

**Counting fact.** Each activation adds one permanently moved vertex to the club, and the vertex sent out is always unmoved.

---

## 4. Progress on Lemma 9′

| Case | Status |
|---|---|
| 3-part club X repeatedly active, partner a 3-part club | Closed (Cranston–Rabern Lemma 9 + ω ≤ 5 ⇒ K6), argued |
| 3-part X repeatedly active, partner a K2 club of P3 | Closed, argued (see below) |
| K2 club re-entry, three different senders | Impossible, argued (pigeonhole) |
| K2 club, one club sends all three entries | Closed (Lemma 9 transfer), argued |
| K2 club, double send, ping-pong timing, third entry from the same club | Closed, argued |
| K2 club, double send, ping-pong timing, third entry from the other 3-part | **Open** |
| K2 club, double send, other timings (X activated between sends; arrival from the other part) | **Open** |
| K2 club, Options B and C (X sends entries 1 and 3, or 2 and 3) | **Open** |
| Path clubs (s + 1 entries) | **Open**; pigeonhole does not apply |

**Lemma 9 transfer (3-part X, K2 partner Y).** Cranston–Rabern Claims 1–5 go through:
- Claims 1–3: Y_d = Y_b, using d ≥ a + 2. Lemma 5(b) needs χ ≥ 4 only in X's part, and v_b ∈ X_d.
- Claim 4: trivial, since Y_c = {v_a, v_b}.
- Claim 5: needs |X_{b+1}| ≥ 3, which holds. It concludes X is joined to Y, giving K6.

**Pigeonhole.** At its move time, an entering vertex's own-part neighbours are exactly its K4-mates. q ~ p and x ~ p, q, and there are only two 3-parts. So two of the three entering vertices come from the same club X: a double send.

**Ping-pong details.** X sends p at t1; the club Z returns z_a to X at t1+1; X sends q at t1+2.
- Z's two exits are its original vertices z_a and z_b.
- By Lemma 6(b), z_b ~ p, q, z_a and z_b ≁ m1, m2 (X's other members).
- Lemma 5(a) forces z_b's split to be (4,3,2), so z_b exits to the other 3-part.
- The third entrant x ∈ {m1, m2} or x ∈ N4(p) ∩ N4(q). Here N4(p) is p's 4 neighbours in the other 3-part at p's move time.
  - x ∈ {m1, m2}: closed (Lemma 9 transfer).
  - x ∈ N4(p) ∩ N4(q): open. Lemma 6(b) at t3 lets at most one of p, q have ≥ 2 neighbours in A_x − x.

**Useful general facts:**
- At each send of u into a K2 club {a, b}, at most one of a, b has ≥ 2 neighbours in the sender's K4 minus u. Otherwise there is a K6.
- In a double send at times a < b with no activation of X in between, u1 is joined to A_X^b. So {u1} ∪ A_X^b = K5, and the other club vertex has ≤ 1 neighbour in A_X^b − u2.
- Ping-pong sub-case: an induced K3∨(K2+K1) appears. That is a Lemma 3.10 exception, so not reducible on its own.

---

## 5. Computational evidence (code in `bk_code.tgz`)

- **Route (a), static local reducibility** (`reentry/reentry.py`).
  - The 14-vertex forced re-entry configuration survives on the first iteration with only its forced edges.
  - Conclusion: local reducibility alone cannot prove re-entry. Dynamic (move-sequence) constraints are necessary.
- **Simulation** (`reentry/sim.py`, `sim2.py`, `trace2.py`).
  - Exhaustive DFS over Cranston–Rabern move sequences on known critical graphs.
  - Exhausted endings occur only with all-bipartite parts: M7,2 with r = (2,2,2), 8 endings. There a K2 club is entered three times by senders that are themselves in bipartite parts.
  - No exhaustion for C5[K3] with (3,2,2) or (4,3), M7,2 with (3,3), M7,1 with (2,2,2) or (3,3), or the C5 blow-up (3,2,2,2,2) (Δ = 6, ω = 5) with (3,2).
  - Evidence that Lemma 9′ holds when all senders into the bipartite part are K4s.

---

## 6. NEXT TASK: bounded-window search to finish Lemma 9′

Encode the open branches of Section 4 as SAT/CEGAR over a bounded history.

**Objects:**
- The K2 club Z = {z_a, z_b} in P3.
- Entries e1 < e2 < e3 (e3 exhausts); exits z_a after e1 and z_b after e2.
- Sender clubs: X sends two of the entries; at most one other club X′ sends the third.
- Arrivals into X between its two sends; each arrival is from P3 (a former Z member) or from the other 3-part.
- Each active K4 is 4 named vertices.

**Variables:**
- Adjacency among the window vertices.
- Part membership of each window vertex at each time step.
- Each mover's split at its move time:
  - (3,4,2) for a forced entry into P3;
  - (3,3,·) for a move to the other 3-part;
  - exits from triangles in P3: P3-degree 2 and 3-part split (3,3), (3,4) or (4,3).

**Constraints:**
- Lemma 4(5) caps.
- Lemma 5(a) for every vertex of each active K4 and each active triangle: ≥ 3 neighbours in one 3-chromatic component of the other 3-part, ≥ 2 in one component of P3. These introduce extra vertices; bound how many.
- Lemma 6(b) at each send.
- ω ≤ 5.
- Degree ≤ 9.
- No induced member of the d1-AT catalogue (`data/catalogue/d1AT_minimal_6to9.g6`, 11,604 graphs) or the 81 α ≤ 2 configurations (`alpha2_configs.g6`). Canonicalise with nauty `labelg`.

**Branches:**
- Option A, B or C (which two entries X sends).
- Timing: ping-pong, or X activated k ≥ 1 times between its sends.
- Where X's arrival comes from.

**Goal:** UNSAT on every branch (then Lemma 9′ for K2 clubs is proved), or an explicit surviving history (send it to Cranston). Then do path clubs.

**After that:** write up K6 at Δ = 9 and send the note to Dan Cranston. Draft note: claude.ai/artifact/H85B8Kpaoppv88RVvgYgcz. Its Q3 should say that local reducibility provably cannot settle re-entry.

---

## 7. Other pending items

- Finish the independent re-check of α = 3 for n = 16–24, and α = 4 for n = 25–29, on the iMac. Stop the Lemma B run there first.
- Write up "7-mules with α ≤ 3".
- The older write-up (Docs artifact, revision 14) predates the descent analysis and the K6 work and needs updating.

---

## 8. Key references

- Cranston–Rabern, "Graphs with χ = Δ have big cliques", arXiv 1305.3526 (Section 2 machinery, Lemmas 4–9, Theorem 3).
- Rabern, "Partitioning and coloring graphs with degree constraints", arXiv 1202.5855 (Thms 2.1, 2.2, Cor. 3.1).
- Cranston–Rabern, "Conjectures equivalent to BK that appear weaker", arXiv 1203.5380 (Lemmas 2.16, 3.3, 3.8, 3.10; mules M7,1, M7,2, M8).
- Galindo–McDonald, arXiv 2408.12693 (Δ = 9 status: K5 known).
- Chen, arXiv 2611.05423 (BK for Δ ≥ 750; probabilistic; not useful at Δ = 9).
