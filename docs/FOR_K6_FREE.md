# Notes on `proofs/k6-free`: additions, a reading for other degrees, and what is open (20 December 2026)

Written for the author of `github.com/cvlessis/bkdb`, `proofs/k6-free` (commit `a55194f`), which proves in Lean
that a graph with Δ ≤ 9 and no K6 is 8-colourable. Everything below is built on that proof and is meant to be
built on in turn. Notation is the manuscript's: hole h, 5-colourable A, 3-colourable R, J = A + h, cost
e(A) + e(R) − 2|A|; a vertex v of J is *removable* if J − v is 5-colourable.

Each statement carries one of four labels.

* **Lean** — compiled on top of commit `a55194f` with Lean 4.37.0 and Mathlib v4.37.0; `#print axioms` gives
  `propext`, `Classical.choice`, `Quot.sound` only.
* **computed** — exact arithmetic by `research/scripts/frame_arith.py` in this repository.
* **argued** — a written argument read by one reader; not formalised.
* **open** — not known to us.

## 0. What was checked about the proof itself

On a GitHub runner, from a fetch of `a55194f` by hash: no `sorry`, `axiom`, `native_decide`, `unsafe` or
`extern` in the sources; the Mathlib revision is the official v4.37.0 tag; `lake build` succeeds; `#print axioms`
of `four_colour`, `hyperMatching`, `referenceState`, `colorable_of_cliqueFree_six` and
`colorable_of_cliqueFree_six_finite` gives the three standard axioms; a restatement written by us with Mathlib
names only (degree ≤ 9 and not 8-colourable ⇒ not K6-free) follows from it; `verify.sh` passes. Not checked:
the manuscript line by line, and priority.

## 1. Lean to drop in: `BK9/Cross.lean`

File: `proofs/k6-free-additions/Cross.lean` in this repository. Copy it to `BK9/Cross.lean`; it imports
`BK9.Partition` only. `lake build BK9.Cross` takes about a second after the main build.

`BK9/Partition.lean` moves the hole inside one side (`Feasible.move_left`, `Feasible.move_right`). The new file
moves a vertex across the two sides.

| Theorem | Statement | Uses K6-free |
| --- | --- | --- |
| `Feasible.cross`, `cost_cross` | If v ∈ A and R + v is 3-colourable, (h, A − v, R + v) is a state; its cost is the old cost + d_R(v) − d_A(v) + 2. | no |
| `Optimal.degIn_cross_le` | At an optimum, such a v has d_A(v) ≤ d_R(v) + 2. | no |
| `Optimal.degIn_J_le_six` | **Every** vertex of J has at most six neighbours in J, removable or not. | no |
| `Optimal.degIn_R_of_six` | A vertex of A with six neighbours in J has exactly three neighbours in R. | no |
| `Optimal.exists_crit_five_six` | J contains a set S that is not 5-colourable, with every S − v 5-colourable, in which every vertex has five or six neighbours. | no |
| `Optimal.not_colOn_cross_of_six` | For v ∈ A with six neighbours in J, R + v is **not** 3-colourable. | yes |
| `Feasible.swap`, `cost_swap`, `Optimal.swap_le` | Exchange of v ∈ A with u ∈ R when both sides stay colourable; at an optimum d_A(v) + d_R(u) + 2·[u ~ v] ≤ d_A(u) + d_R(v). | no |

All **Lean**. Two of the proofs in words:

* *Degree at most six.* If R + v is 3-colourable, optimality gives d_A(v) ≤ d_R(v) + 2, and with
  d_A(v) + d_R(v) + [v ~ h] ≤ 9 this gives d_J(v) ≤ 6. If R + v is not 3-colourable, d_R(v) ≥ 3 and again
  d_J(v) ≤ 6.
* *R + v is not 3-colourable.* Suppose it is, with d_J(v) = 6. Then d_R(v) = 3, d_A(v) = 5 and v ~ h, so the
  move costs nothing and (h, A − v, R + v) is optimal. There the hole has five neighbours in A, which
  `Optimal.hole_degrees` excludes in a K6-free graph.

## 2. What these give

1. **The hypothesis of the matching lemma can be strengthened for free.** `MatchingTheorem` asks for degree at
   most six at removable vertices. At an optimal state it holds at every vertex of J. So G[J] has maximum
   degree at most 6 and chromatic number at least 6: it is a "χ = Δ" problem one size down, and S above is its
   vertex-critical core. (**Lean**)
2. **Every vertex of A of degree six in J sees a rigid triple.** Its three neighbours in R get three different
   colours in every 3-colouring of R, exactly as the three neighbours of the hole do. For a removable such
   vertex this is weaker than the mark (a triangle component of R). For a non-removable one it is new
   information, and those are the vertices §2 of the manuscript says nothing about. (**Lean**, as
   non-colourability of R + v.)
3. **Is the triple always a triangle component?** (**open**) The Brooks argument (`tight_clique` with k = 3 on
   R + v) needs d_{R+v}(u) ≤ 3 for every u ∈ R with R + v − u 3-colourable. `Optimal.swap_le` gives exactly
   that whenever A − v + u is 5-colourable. So the only obstruction is a vertex u ∈ R with: u not adjacent to
   h; deg(u) = 9; exactly five neighbours in A − v; A − v + u not 5-colourable; d_R(u) + [u ~ v] = 4.
   (**argued**: the arithmetic of the last sentence is by hand.) If that configuration can be excluded, every
   vertex of degree six in J has a mark, removable or not.

## 3. Reading the proof for other degrees

Let Δ ≤ D and D − 1 = k + r. With a k-colourable side, an r-colourable side and cost e(A) + e(R) − (k − r)|A|,
the same first steps give: d_A(h) = k forces K_{k+1} by Brooks; otherwise d_A(h) = k + 1, d_R(h) = r; and the
cross move gives d_J(v) ≤ k + 1 for every v ∈ J, for every k and r (**argued**; **Lean** at k = 5, r = 3).
The manuscript is the case (k, r) = (5, 3).

| r | clique | at D = 9 | state |
| --- | --- | --- | --- |
| 3 | K_{D−3} | K6 | **Lean** (the manuscript) |
| 2 | K_{D−2} | K7 | open |
| 1 | K_{D−1} | K8 | open |
| 0 | K_D | K9 | Borodin–Kostochka |

For r = 3 and general k = D − 4 (**argued**, from reading §2 once closely):

* Uniform in k: the hole degrees; the K4 mark; Claim 2.1 (the count is (k − 1) + 3 + 3 = D + 1); Claim 2.2
  (a witness has k − 1 neighbours in A and 2 in the rest of R); the first half of Claim 2.3.
* Uses 9 as a number: the second half of Claim 2.3 (a second common neighbour gives a 6-clique, which is
  forbidden only for k = 5) and the step of §2.4 that puts every high in R_0 (needs the tracked clique to have
  at most 5 vertices). For k ≥ 6 the natural repaired conclusion is weaker: the high neighbours of a high lie
  in one triangle.
* r = 2: the witness count of Claim 2.1 becomes (k − 1) + 2 + 2 = D, one short of a contradiction. The small
  side then has odd cycles as marks. `research/club-k6-lean/BK/` in this repository (`Brooks.lean`, `Lemma4.lean`,
  `Partition.lean`; core Lean, no Mathlib) has the odd-cycle side worked out for parts of size 2.

## 4. The critical case of the k-colour lemma, and the gap

**Statement (argued, arithmetic computed).** Let k ≥ 5 and let H be a (k + 1)-critical graph with maximum degree
at most k + 1.
(i) If every vertex of degree k + 1 has at most one neighbour of degree k + 1, then H = K_{k+1}.
(ii) If k ≥ 7 and every vertex of degree k + 1 has at most two neighbours of degree k + 1, then H = K_{k+1}.
For k = 6 the count in (ii) leaves orders 10 and 13; for k = 5 it leaves 7, 9, 11, 12, 14, 16, 21.

Proof. Write c = k + 1, "high" for degree c, "low" for degree c − 1, n_H and n_L for their numbers, L for the
graph induced by the lows.
* Gallai: the blocks of L are complete graphs or odd cycles.
* Kostochka–Yancey: a c-critical graph that is not c-Ore has 2|E| ≥ ((c + 1)(c − 2)n − y_c)/(c − 1), with
  y_c = c² − 5c + 2 for c ≥ 6.
* A c-Ore graph other than K_c has a vertex of degree at least c + 1 when c ≥ 6: in the last composition the
  two merged vertices have degree sum at least 3(c − 1) − 2 = 3c − 5 > 2c. So H is not c-Ore unless H = K_c.
  (**computed** for all compositions K_c ∘ K_c, c = 5, 6, 7: smallest maximum degree 5, 7, 8.)
* In (i) the highs induce a graph of maximum degree 1, so χ(L) ≥ k − 1 ≥ 4, so L contains K_{k−1}. Counting the
  edges between highs and lows from both sides: k·n_H ≤ k·n_L − (k − 1)(k − 2). With 2|E| = kn + n_H the
  Kostochka–Yancey bound gives n_H ≥ ((k − 2)n − (k² − 3k − 2))/k. Together: n ≤ k + 1 − 2/(k − 4) < k + 2.
  (**computed**: no order n ≥ k + 2 survives for k = 5, …, 15.)
* In (ii) the highs induce paths and cycles, so χ(L) ≥ k − 2 and (k − 1)·n_H ≤ k·n_L − 2e(L), with
  e(L) ≥ (k − 2)(k − 3)/2. This gives n ≤ k + 3 + (6k − 4)/(k² − 5k + 2), and n = k + 3 fails by integrality
  (at least 4 highs needed, at most 3 allowed). **Computed** for k = 7, …, 30: the only surviving order is
  n = k + 2. No c-critical graph has c + 1 vertices (its non-edges would form a star, leaving a K_c). ∎

Where this sits. (i) for c ≥ 8 is contained in Rabern, "Coloring Δ-critical graphs with small high vertex
cliques" (K_χ is the only critical graph with χ ≥ Δ ≥ 6 and ω of the high-vertex graph at most ⌊Δ/2⌋ − 2); for
c = 7 in Rabern, "Partitioning and coloring graphs with degree constraints"; for c = 6 it is the special case
"every vertex removable" of the manuscript's five-colour lemma. What the count adds is one uniform ten-line
proof and (ii). We have not searched whether (ii) is in the literature.

**The gap (open).** The manuscript's five-colour lemma is stronger than (i) at k = 5: it constrains only
*removable* vertices of J, and §2.4 delivers exactly that. (i) needs the bound at every vertex of degree k + 1
of a critical subgraph of J, and a vertex of degree 6 in a critical subset S ⊆ J need not be removable in J
(J may have a second obstruction that avoids it).

> **Open lemma.** At a suitable optimal state there is a critical set S ⊆ J (not 5-colourable, every S − v
> 5-colourable) in which every vertex with six neighbours in S has at most one (or at most two) neighbours with
> six neighbours in S.

If it holds, §§3–4 of the manuscript are replaced on paper by the count above, and the same route is available
for every k ≥ 5, which is what D = 11 and D = 12 would need (with a repaired §2.4 and part (ii)). In Lean
nothing gets shorter, because Kostochka–Yancey is not formalised. Known towards it (**argued**): a removable
vertex of degree 5 has only removable neighbours (`colOn_erase_of_adj`); a removable vertex of degree 6 has at
most two non-removable neighbours; item 2 of §2 above for the non-removable ones.

## 5. A bound on the order of a counterexample at Δ = 9

Let G be vertex-critical with χ = 9, Δ ≤ 9 and no K9, and G′ a 9-critical spanning subgraph. G′ is not 9-Ore
(§4), so 2|E(G′)| ≥ (70n − 38)/8, hence **at least 0.75n − 4.75 vertices have degree 9** (**argued** from the
quoted theorem). If every vertex of degree 9 has at most s neighbours of degree 9, then (9 − s)·n_H ≤ 8·n_L,
and (**computed**):

| s (high neighbours of a high, at most) | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| largest possible order | 18 | 21 | 25 | 33 | 57 | 209 | no bound |

So: **any lemma of the form "every vertex of degree 9 has at least three neighbours of degree 8" bounds the
order by 209**, "at least four" by 57, "at least five" by 33. Conversely a counterexample on more than 209
vertices has a vertex of degree 9 with at most two neighbours of degree 8, and the average number of
degree-8 neighbours of a degree-9 vertex is at most 8·n_L/n_H ≤ 8(0.25n + 4.75)/(0.75n − 4.75), which tends
to 8/3. A statement about the degree-9 vertices of G transfers to G′
(a vertex of degree 9 in G′ keeps all its edges, and a neighbour of degree at most 8 in G has degree 8 in G′).
Cranston–Rabern show that the high-vertex graph of a counterexample has clique number at least Δ − 5 = 4, so
s ≥ 3 always.

## 6. D = 8 (argued)

For k = 4 the target is K5, and the second half of Claim 2.3 disappears: the vertex that revisits the tracked
triangle is adjacent to the one that left, so a different vertex would complete a K5. The marks never change,
§2.4 goes through with S = Q, and no two highs are adjacent. `BK9.Hyper.four_colour` then applies:

> If Δ(G) ≤ 8, G has no 7-colouring and no K5, then at a reference state G[A + h] has a component isomorphic to
> O5.

So "χ ≥ 8 = Δ ⇒ K5" (an open case of Cranston–Rabern's conjecture) comes down to excluding that component.
Its two vertices of degree 5 are the highs; its seven vertices of degree 4 have three or four neighbours in R.
Not excluded by us. O5 is a 5-Ore graph of maximum degree 5, which is why the count of §4 says nothing at k = 4.

## 7. Things to build, in the order we would try them

1. Exclude the configuration of §2 item 3 (a mark for every vertex of degree six in J). Tools: `Optimal.swap_le`,
   `Optimal.not_colOn_cross_of_six`, `tight_clique`.
2. The open lemma of §4, or a counterexample to it at an optimal state.
3. A Lean statement of §6: parametrise `Partition.lean`, `Witnesses.lean`, `Reference.lean` by k (with D = k + 4)
   as far as Claim 2.2, then specialise to k = 4 and feed `four_colour`.
4. The repair of §2.4 for k = 7, 8.
5. Any "at least three low neighbours" statement for §5.

## 8. Reproduce

* Lean: copy `proofs/k6-free-additions/Cross.lean` to `BK9/Cross.lean` in `proofs/k6-free` at `a55194f`, then
  `lake build BK9.Cross` and `#print axioms BK9.K6Free.Optimal.not_colOn_cross_of_six`.
* Arithmetic: `python3 research/scripts/frame_arith.py` (standard library, a few seconds).
* Sources quoted, from abstracts and extracts rather than full texts: Kostochka–Yancey, "Ore's conjecture on
  color-critical graphs is almost true" and "A Brooks-type result for sparse critical graphs"; Rabern,
  arXiv 1102.1023 and 1202.5855; Kostochka–Rabern–Stiebitz, "Graphs with chromatic number close to maximum
  degree"; Cranston–Rabern, arXiv 1203.5380 and 1305.3526.
