> Export of the Claude Doc "Toward K6 at Δ = 9 via (3,3,2) Mozhan partitions" (rev 12, 2026-11-08), live at <https://claude.ai/artifact/H85B8Kpaoppv88RVvgYgcz> (private). The K6 reduction skeleton: Steps 1–3 and the statement of Lemma 9′. All steps *argued*.

# Toward K6 at Δ = 9 via (3,3,2) Mozhan partitions

Nov 8, 2026 · Brian Rabern

## 1. Summary

We try to push the clique bound for graphs with χ = Δ = 9 from K5 (Borodin–Kostochka 1977) to K6, i.e. to extend Mozhan's ⌊(2Δ+1)/3⌋ bound down to Δ = 9. The tool is the Mozhan partition machinery of Cranston–Rabern ([arXiv 1305.3526](https://arxiv.org/abs/1305.3526), Section 2), run with r = (3,3,2), so one part is bipartite.

Everything is reduced, by arguments we believe but have not had checked, to one combinatorial statement about move sequences: a **re-entry lemma** for clubs in the bipartite part (Section 6). Two-colour parts are exactly where CR's Lemma 5(c) and Lemma 9 lose their counting, which is presumably why Mozhan needs Δ ≥ 10.

Status of every step below: argued by hand, not independently verified. We would value a quick judgement of whether the reduction is sound and whether the open lemma is tractable or a known wall.

## 2. Setup

Let G be 9-critical with Δ(G) = 9 and suppose ω(G) ≤ 5; we seek a contradiction (ω ≤ 4 is excluded by Borodin–Kostochka). Take a minimum (r1, r2, r3)-partition P = (P1, P2, P3) with r = (3,3,2) in the sense of CR Definition 1, allowing r3 = 2. So P1, P2 are the 3-parts and P3 is the bipartite part.

We use CR's moves, move sequences and clubs verbatim (Definitions 2–5), with their rules for a maximal sequence: each vertex moves at most once, and the active component at time t is not joined to the active component at time t+1. With s = 3 the spread condition sp(S) ≤ 2 holds automatically.

What changes with r3 = 2:

- Lemma 4(1): an active component in P3 is K3 **or an odd cycle** (Brooks), not necessarily complete.

- Lemma 4(2): moving u into P3 produces a K3 or an odd cycle through u.

- Outside the active component, G\[P3\] is bipartite (Definition 1) but may contain vertices of P3-degree 3, since a move from P3 with profile (3,3,3) leaves σ unchanged. Only components created by a move into P3 are controlled: by Lemma 4(1) applied to the new partition, such a component is a triangle or an induced odd cycle.

## 3. Step 1: Rabern's partition theorem, outcome (1)

Apply Rabern's Theorem 2.1 ([arXiv 1202.5855](https://arxiv.org/abs/1202.5855)) to G with k = 3, r = (3,3,2), d = 8. The hypothesis w(r) = 8 ≥ max{Δ + 1 − k, d} = 8 holds.

Outcome (1) gives an induced Q on 9 vertices partitioned into cliques F1, F2, F3 of sizes 4, 3, 2, with \|F1^d\| ≥ 2, \|F2^d\|, \|F3^d\| ≥ 1, and every d-movable vertex universal in Q. The universal set U has \|U\| ≥ 4 and \|U \\ F1\| ≥ 2, so F1 ∪ U is a clique of size at least 4 + 2 = 6.

So outcome (1) always gives K6. This step is independent of the move-sequence argument below. It is recorded because outcome (2) (obstructions are K4s with at least three degree-9 vertices, and odd cycles whose degree-8 vertices are pairwise non-adjacent) may help with the open lemma.

## 4. Step 2: what transfers from CR Section 2

**(a) Lemma 8 is not needed.** CR use transitivity of joinedness to merge the full clubs joined to the final active component A. With s = 3, A plus a single joined club already gives a clique of size (r_A + 1) + r_i ≥ 6: either 4 + 2, 4 + 3, or 3 + 3.

**(b) Joinedness never blocks a move when ω ≤ 5.** For consecutive active components the possible cases are below. In every case a block yields K6 or a contradiction.

| Active at t     | Active at t+1                | If joined                                                         |
|-----------------|------------------------------|-------------------------------------------------------------------|
| K4 in a 3-part  | K4 in the other 3-part       | K7                                                                |
| K4 in a 3-part  | triangle in P3               | K6                                                                |
| K4 in a 3-part  | odd cycle (length ≥ 5) in P3 | each y in A−x gets ≥ 4 neighbours in P3, contradicting Lemma 4(5) |
| triangle in P3  | K4 in a 3-part               | K6                                                                |
| odd cycle in P3 | K4 in a 3-part               | induced K3 ∨ P4, which is d1-choosable (CR Lemma 3.10)            |

**(c) The 3-part restriction is CR verbatim.** If moves are confined to P1 and P2 (P3 frozen), Lemmas 4–7 and 9 apply with H = G\[P1 ∪ P2\]. Here χ(H) = 7, since otherwise 2-colour P3. Lemma 5(c) needs χ(A1) ≥ 4 only for the active part, which is a 3-part. Lemma 5(b) does not use χ(A_i) ≥ 3 for i \> 1.

## 5. Step 3: terminal analysis

**Claim.** If the final active component of a maximal move sequence contains an unmoved vertex, then G contains K6 (or we reach a contradiction).

**Profiles.** Write (d\_{P1}, d\_{P2}, d\_{P3}). An unmoved x in an active K4 in P1 has d\_{P1}(x) = 3, d\_{P2}(x) ∈ {3, 4} and d\_{P3}(x) ∈ {2, 3}. A smaller value 8-colours G; the upper bounds are Lemma 4(5). Unmoved w in an active odd cycle or triangle of P3 has d\_{P3}(w) = 2 and (d\_{P1}, d\_{P2}) ∈ {(3,3), (3,4), (4,3)}.

1.  **Active K4 in a 3-part.** If d\_{P2}(x) = 3, the move to P2 is legal by 4(b). Otherwise x has profile (3, 4, 2) and d(x) = 9. Moving x into P3 must close an odd cycle C through x, else G is 8-colourable. If \|C\| ≥ 5 the move is legal by 4(b). If C = x + D is a triangle, it is blocked only when A−x is joined to D, and then A ∪ D = K6.

2.  **Active triangle C in P3.** Unmoved w has a 3-part with exactly 3 neighbours, forming a K3 component T. The move is blocked only if C−w is joined to T, and then C ∪ T = K6.

3.  **Active odd cycle C, \|C\| ≥ 5, in P3.** A blocked move of unmoved w means the induced path C−w (≥ 4 vertices) is joined to an induced K3 T. Then G contains an induced K3 ∨ P4, which is d1-choosable, contradicting criticality at Δ = 9.

So maximality plus an unmoved vertex in the final active component always ends in K6 or a contradiction.

## 6. The open lemma

By Steps 2(b) and 3, joinedness never stops the process. It stops only when the active component consists entirely of vertices that have already moved. So it suffices to prove:

**Lemma 9′.** Moves can be chosen so that the active component always contains an unmoved vertex. The sequence would then be infinite with each vertex moving at most once, which is impossible.

**Counting.** Each activation of a club adds one permanently moved vertex: the arriving vertex never moves again, and the vertex sent out is unmoved.

| Club                     | Size when inactive | Exhausted at activation | Bound needed     |
|--------------------------|--------------------|-------------------------|------------------|
| K3 in a 3-part           | 3                  | 4th                     | ≤ 3 (CR Lemma 9) |
| K2 in P3                 | 2                  | 3rd                     | ≤ 2              |
| path on s vertices in P3 | s                  | (s+1)th                 | ≤ s              |

**What transfers (argued).** CR Lemma 9 bounds a repeatedly active club X by 3 activations. Its proof also works when X lies in a 3-part and its partner Y is a K2 club of P3.

- **Claims 1–3.** Y is activated only at a+1 and b+1, so Y_d = Y_b = {v_a, y′} (this uses d ≥ a+2, since X is not active at a+1). Lemma 6 runs as written. Its Lemma 5(b) step needs χ ≥ 4 only in X's part, and v_b ∈ X_d because v_b ≠ v\_{d−1}.

- **Claim 4.** Trivial, since Y_c = {v_a, v_b}.

- **Claim 5.** Uses \|X\_{b+1}\| ≥ 3, which holds. It gives X joined to Y, hence K4 ∪ K2 = K6.

So with ω ≤ 5, no 3-part club is active 4 times, whether its partner is a 3-part club or a K2 club of P3.

**What remains.** Only clubs of P3 that are themselves activated repeatedly. Here the counts \|X_d ∩ X_a\| ≥ 3 and \|X\_{b+1}\| ≥ 3 fail, and Lemma 5(c)'s recolouring has two colours. P3 is entered only when every unmoved vertex of the active K4 has profile (3, 4, 2), and a first entry is always safe.

> **Re-entry lemma (open).** No K2 club of P3 is activated a third time, and no path club of P3 on s vertices is activated an (s+1)th time.

**A possible handle on the K2 case.** Suppose the K2 club X sends v_a to a 3-part club Y, so Y\_{a+1} = Y_a + v_a is an active K4. Lemma 6(b), with u = v_a, says each vertex of X\_{a+1} having at least 2 neighbours in Y_a is joined to Y\_{a+1}. If both vertices are, we get K6. So at most one vertex of each K2 club is heavily attached to each 3-part partner. We have not turned this asymmetry into a proof.

**State on 19 December 2026 (this section is the text of 8 November; it is kept as written).** The re-entry lemma
is now handled in the form "no club is the first to be exhausted", in three parts: 3-part clubs
(`docs/archive/LEMMA9_AUDIT.md`, Proposition L9, argued), path clubs (`research/swap/hist/CANONICAL.md`, Theorem T′, argued,
under rules for the choice of moves), K2 clubs (`research/swap/hist/K2X.md`, computed: all 189 club-local cases
refuted, case splits by hand). Nothing of this has been read by a person and the computation has one
implementation, so the lemma is not proved; see `docs/STATUS.md`.

## 7. Questions

1.  Is it right that the only obstruction to running Mozhan/CR at Δ = 9 is the bipartite part, and is that why Mozhan's bound starts at Δ ≥ 10?

2.  Are Steps 2 and 3 sound, in particular the uses of Lemma 4(5) and of CR Lemma 3.10 for induced K3 ∨ P4?

3.  Is the re-entry lemma tractable? Is there a known counterexample pattern, or a better choice of minimality (e.g. also minimising edges inside P3) that removes re-entry?

4.  Is K6 at χ = Δ = 9 still open? As far as we can tell the best known is K5 ([Galindo–McDonald, arXiv 2408.12693](https://arxiv.org/abs/2408.12693)).

## Sources

- Cranston, Rabern, Graphs with χ = Δ have big cliques, [arXiv 1305.3526](https://arxiv.org/abs/1305.3526)

- Rabern, Partitioning and coloring graphs with degree constraints, [arXiv 1202.5855](https://arxiv.org/abs/1202.5855)

- Cranston, Rabern, Conjectures equivalent to the Borodin–Kostochka conjecture that appear weaker, [arXiv 1203.5380](https://arxiv.org/abs/1203.5380)
