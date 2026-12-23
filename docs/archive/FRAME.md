# The (k, r) frame: reading the five-plus-three proof for other degrees (20 December 2026)

**Status: read and argued by one reader in one sitting, except where a line says otherwise. Since written:
observation (a) of §6 is in Lean for k = 5 (`proofs/k6-free-additions/Cross.lean`), and the arithmetic of §§6–8 is
computed (`research/scripts/frame_arith.py`), which corrected two numbers. The version to hand to someone else is
`docs/FOR_K6_FREE.md`.**
Source read: `six-cliques.tex` in `github.com/cvlessis/bkdb`, `proofs/k6-free`, commit `a55194f`
(§§1–2 closely, §§3–4 once). That proof is not ours (`docs/EXTERNAL_K6.md`).

## 1. The frame

Let Δ(G) ≤ D, G vertex-minimal with no (D − 1)-colouring. Write D − 1 = k + r. Leave a hole h, a
k-colourable side A and an r-colourable side R, at minimum cost. Then d_A(h) ≥ k and d_R(h) ≥ r, with one unit
of slack. If d_A(h) = k, Brooks' theorem on the A side gives K_{k+1}. Otherwise d_A(h) = k + 1 and d_R(h) = r,
and J = A + h is a graph with no k-colouring whose removable vertices have degree k or k + 1 ("low", "high").
The small side is used only to bound how the highs are adjacent to one another. Then a lemma about J alone
("no k-colouring, removable degrees ≤ k + 1, highs sparse ⇒ K_{k+1}") finishes.

| r | clique obtained | at D = 9 | state |
| --- | --- | --- | --- |
| 3 | K_{D−3} | K6 (k = 5) | proved (theirs) |
| 2 | K_{D−2} | K7 (k = 6) | open; the small side has odd cycles as marks |
| 1 | K_{D−1} | K8 | open |
| 0 | K_D | K9 | Borodin–Kostochka |

Their own proof of the lemma for k = 5 peels again: 5 = 1 + 4 (an independent set, then a four-colour lemma),
and 4 = 2 + 2 (odd cycles, a first-return argument credited to Landon Rabern's partition paper). So the whole
proof is 8 = 3 + 1 + 2 + 2 done one layer at a time. Our club argument is the flat version 8 = 3 + 3 + 2.

## 2. Their §2 for general k = D − 4 (r = 3): what is uniform and what is not

Uniform in k (checked line by line against the text):
* the hole has k + 1 neighbours in A and 3 in R; a high's three neighbours in R are a triangle component;
  the mark Q is a K4 with no edge to the rest of R;
* Claim 2.1 (a witness supplies the repeated colour; at most two witnesses): the count is
  (k − 1) + 3 + 3 = D + 1;
* Claim 2.2 (at least two permitted departures; three if Q has a unique common neighbour): the witnesses have
  exactly k − 1 neighbours in A and D − 3 − (k − 1) = 2 in the rest of R, for every k;
* first half of Claim 2.3 (the vertex that revisits the tracked triangle is adjacent to the one that left).

Uses D = 9 as a number:
* second half of Claim 2.3: "a second common neighbour would give a six-clique". For k ≥ 6 a K6 is allowed.
  What survives: the marks of a tracked triangle stay inside one clique S, and |S| ≤ ω ≤ k.
* §2.4: "Q contains at least two members of R_0 and has three permitted departures" needs |S| ≤ 5. With a
  larger S the step "every high lies in R_0" is not proved by this argument.
* If that step is repaired, the conclusion for general k is weaker than a matching: the high neighbours of a
  high lie in one triangle, so the highs induce a graph whose components are cliques on at most 3 vertices.
  The lemma about J would have to accept that hypothesis.

So D = 11 and D = 12 need (a) a repair of §2.4 and (b) a k-colour lemma for k = 7, 8 with "components of the
high graph are cliques of order at most 3". Published theorems of this kind for vertex-critical graphs
(Kierstead–Kostochka; Rabern; Kostochka–Rabern–Stiebitz: small cliques among the vertices of maximum degree
force K_Δ) are the natural source; they would have to be re-proved with the degree condition on removable
vertices only. Not checked against the papers.

## 3. D = 8 (k = 4): a reduction that their text seems to give as it stands

At k = 4 the target K_{k+1} = K5 kills the second half of Claim 2.3 outright: the revisiting vertex z is
adjacent to the vertex p that left, so Q + z would be a K5. Hence z = p always, the marks never change, and
with "permit p when there is no witness against p" (at least two permitted, by Claim 2.1):

* §2.4 goes through with S = Q: every high lies in R_0, and **no two highs are adjacent**.
* Their Lemma 4 (four colours), which is in their Lean as `BK9.Hyper.four_colour`, then applies to J.

> **Reduction (argued).** If Δ(G) ≤ 8, G has no 7-colouring and no K5, then at a reference state G[A + h] has a
> component isomorphic to O5 (triangle T, four-clique F, two non-adjacent vertices each joined to T and to one
> pair of F).

So Cranston–Rabern's open case D = 8 (χ ≥ 8 = Δ ⇒ K5) comes down to excluding that one component. Known about
it: its two vertices of degree 5 are the highs, each with exactly three neighbours in R forming a triangle
component; its seven vertices of degree 4 have three or four neighbours in R, and for none of them is R plus
the vertex 3-colourable. Not excluded here. One hour of trying did not find the contradiction.

## 4. Where the tools of this repository would enter

* r = 2 (K7 at D = 9, parts 6 + 2): the marks on the small side are odd cycles. Size-first potential,
  Lemma 4 for r = 2 (`research/club-k6-lean/BK/Lemma4.lean`: `regb`), the Parity Lemma and canonical exit are about exactly
  that. Their own four-colour lemma handles odd cycles by a first-return argument, in a smaller setting.
* Brooks' theorem: `research/club-k6-lean/BK/Brooks.lean` proves the degree-3 case by walking the hole; theirs is general k
  by Gallai forests. No gain for their proof as it stands.
* The witness lemma of the club argument (two sends from one club give K4 ∨ K2) has no counterpart in their
  proof and is not needed by it.

## 5. What in the five-plus-three proof is Landon Rabern's

Checked against abstracts and extracts of the papers, not against full texts.

| In their proof | In Rabern's work |
| --- | --- |
| The cost e(A) + e(R) − 2|A| | The potential Σ(‖G[V_i]‖ − r_i|V_i|) of "Partitioning and coloring graphs with degree constraints" (arXiv 1202.5855), for parts (5, 3): the two differ by a constant. They cite the paper. |
| The four-colour lemma (no two highs adjacent ⇒ K5 or O5) | Kostochka–Rabern–Stiebitz 2012: the only vertex-critical graphs with χ ≥ Δ ≥ 5 and independent high vertices are K_χ and O5. Theirs is the same statement with the degree condition on removable vertices only, for hypergraphs. |
| The five-colour lemma (highs form a matching ⇒ K6) | The same family: Rabern, "Coloring Δ-critical graphs with small high vertex cliques" (arXiv 1102.1023): K_χ is the only critical graph with χ ≥ Δ ≥ 6 and ω(H(G)) ≤ ⌊Δ/2⌋ − 2; arXiv 1202.5855: χ ≥ Δ + 1 − p and ω(H(G)) ≤ (χ+1)/(p+1) − 2 give K_χ or O5. At Δ = 6 these allow only independent highs. A matching is one step beyond the published bound. |
| "First return" on odd cycles in the (2,2) split | They credit §2 of arXiv 1202.5855. The same idea is in "Destroying non-complete regular components in graph partitions" (arXiv 1102.1169). |
| Replacing a subgraph by one hyperedge on its contacts; identifying two non-adjacent vertices | The mule technique of Cranston–Rabern (add edges to, or identify vertices of, a proper induced subgraph of a minimum counterexample to control its colourings). A hyperedge is the general form of an added edge. |

So the frame is: **a Mozhan–Rabern partition turns "χ = Δ = D" into "χ = Δ = k + 1 with sparse high vertices",
and a small-high-vertex-clique theorem finishes.** Both halves are his subjects.

## 6. Two observations that would shorten the proof (argued; one gap)

**(a) Every vertex of J has at most k + 1 neighbours in J, not only the removable ones.** Move v from A to R
when R + v is 3-colourable: the cost changes by −d_A(v) + d_R(v) + (k − 3) ≥ 0, and with d(v) ≤ k + 4 this gives
d_J(v) ≤ k + 1 for k ≥ 4. When R + v is not 3-colourable, d_R(v) ≥ 3 and again d_J(v) ≤ k + 1. Their Lean has
moves of the hole inside a side only, so this is not in their text as far as read. Consequence: an edge-critical
subgraph J* of G[J] with χ = k + 1 has Δ(J*) ≤ k + 1, so it is a critical graph with χ = Δ, one size down.

**(b) For critical graphs the k-colour lemma is a short corollary of published theorems.**

> Let k ≥ 5 and let J* be (k + 1)-critical with Δ(J*) ≤ k + 1, in which every vertex of degree k + 1 has at most
> one neighbour of degree k + 1. Then J* = K_{k+1}.

Proof from: Gallai (the vertices of degree k induce a graph L whose blocks are complete graphs or odd cycles);
Kostochka–Yancey (a c-critical graph that is not c-Ore has 2|E| ≥ ((c+1)(c−2)n − y_c)/(c−1), with
y_c = c² − 5c + 2 for c ≥ 6); and the remark that a c-Ore graph other than K_c has a vertex of degree at least
c + 1 when c ≥ 6 (in the last composition the two merged vertices have degree sum at least 3c − 5 > 2c).
With c = k + 1, H the highs, n_H, n_L the numbers of highs and lows:
* χ(H) ≤ 2, so χ(L) ≥ k − 1 ≥ 4, so L contains K_{k−1} and e(L) ≥ (k−1)(k−2)/2;
* counting the edges between H and L from both sides: k·n_H ≤ k·n_L − (k−1)(k−2);
* 2|E| = kn + n_H, so Kostochka–Yancey gives n_H ≥ ((k−2)n − (k² − 3k − 2))/k;
* together: n ≤ k + 1 − 2/(k − 4), which is less than the order of any critical graph other than K_{k+1}.
  (For k = 5: n ≤ 4.)

For k = 4 the remark fails (O5 is a 5-Ore graph with maximum degree 5), which is why O5 is the exception there.

**The gap.** Their §2 bounds the high neighbours of *removable* vertices of J of degree 6. (b) needs it for
every vertex of degree k + 1 of a critical subgraph J*. These agree if every vertex of J* is removable in J,
i.e. if J has only one minimal obstruction. Not proved here. If it holds, §§3–4 of their manuscript (about
three quarters of it) are replaced by the paragraph above, at the price of citing Kostochka–Yancey instead of
being self-contained; their Lean proof would not get shorter, since those theorems are not formalised.

The same computation with "at most two high neighbours" leaves, for every k ≥ 7, only the order n = k + 2
(computed for k ≤ 30; by hand n ≤ k + 3 + (6k − 4)/(k² − 5k + 2) and n = k + 3 fails by integrality), and no
(k + 1)-critical graph has k + 2 vertices. So D = 11 and D = 12 would follow from a repaired §2 (see §2 above)
and the gap. (Corrected: an earlier version said "n ≤ 12" and appealed to Gallai's theorem on small critical
graphs.)

## 7. Order bounds from sparse high vertices

The same count answers "there is no bound on the order" in one situation. Let G be 9-critical with Δ ≤ 9 and
no K9 (a counterexample to Borodin–Kostochka at 9, edge-critical). It is not 9-Ore, so 2|E| ≥ (70n − 38)/8, hence
n_H ≥ 0.75n − 4.75. If every vertex of degree 9 has at most s neighbours of degree 9, then (9 − s)·n_H ≤ 8·n_L and

| s | n at most |
| --- | --- |
| 1 | 18 |
| 2 | 21 |
| 3 | 25 |
| 4 | 33 |
| 5 | 57 |
| 6 | 209 |

(Computed. An earlier version had 35 for s = 4, a slip of the hand count.)

So a counterexample on more than 209 vertices has a vertex of degree 9 with at most two neighbours of degree 8.
For s ≥ 7 the count gives nothing. (Cranston–Rabern: ω(H(G)) ≥ Δ − 5 = 4, so s ≥ 3 always.)

## 8. The ladder again, with (b)

For a split D − 1 = k + r the clique K_{k+1} follows from: (i) Δ(G[J]) ≤ k + 1 (as in (a), with k − r in place
of k − 3); (ii) a bound on the high neighbours of a high, supplied by the small side; (iii) the count.
At D = 9: r = 2 (k = 6) needs "at most one high neighbour" for an immediate contradiction (n ≤ 6) and leaves
the orders 10 and 13 with "at most two" (computed); r = 1 (k = 7) is immediate with "at most one" (n ≤ 7) and
with "at most two". So **K7 and K8 at Δ = 9 are each
equivalent, by this route, to a sparsity statement about one small side**, bipartite for K7 and independent
for K8, plus the gap. At r = 2 the witness count of their Claim 2.1 is (k − 1) + 2 + 2 = D, one short of a
contradiction, so the small-side argument does not transfer as it stands. The odd-cycle tools of this
repository are about that side.

## 9. An honest summary

Of this file only observation (a) at k = 5 is proved (Lean). What this reading adds: the frame; the two places where 9 is used as a number; the
reduction at D = 8; the identification of the pieces with Rabern's theorems; observation (a); the corollary (b)
of Kostochka–Yancey with its gap; the order bounds of §7. (b) and §7 rest on theorems quoted from abstracts and
extracts; their arithmetic is computed.
