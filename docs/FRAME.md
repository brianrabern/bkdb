# The (k, r) frame: reading the five-plus-three proof for other degrees (20 December 2026)

**Status of everything here: read and argued by one reader in one sitting; nothing computed, nothing in Lean.**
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
  Lemma 4 for r = 2 (`lean/BK/Lemma4.lean`: `regb`), the Parity Lemma and canonical exit are about exactly
  that. Their own four-colour lemma handles odd cycles by a first-return argument, in a smaller setting.
* Brooks' theorem: `lean/BK/Brooks.lean` proves the degree-3 case by walking the hole; theirs is general k
  by Gallai forests. No gain for their proof as it stands.
* The witness lemma of the club argument (two sends from one club give K4 ∨ K2) has no counterpart in their
  proof and is not needed by it.

## 5. An honest summary

Their proof of K6 at D = 9 is not improved by anything here. What this reading adds is the frame, the list of
the two places where 9 is used as a number, and the reduction at D = 8.
