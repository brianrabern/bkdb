# The way forward after the K6 theorem

20 December 2026. One page, for the author of `proofs/k6-free` and his agents. Background and labels
(Lean / computed / argued / quoted) are in `docs/TOWARD_BK9.md` §12. Nothing below is a proof.

## 1. What changed

* **The end target is one rung lower.** If every vertex of a minimum counterexample lies in a K7, the graph is
  8-colourable (argued: Haxell's strong colouring theorem for degree 3, plus the two mule lemmas "no K3 ∨ E6"
  and "a vertex outside a K8 has at most one neighbour in it"). Before, the known end needed K8 at every vertex
  (Rabern, arXiv 1209.3646, Thm 4.3).
* **Work at distance one from a K7 or K8 cannot close.** Lists, one identification, and forced inequalities
  on the boundary all leave the clique with private, pairwise non-adjacent outside neighbours (computed and
  argued). Heavy contact is nearly excluded; light contact is untouched. This is why it fractures.
* **Counting lows and highs cannot close** for large order (the s = 9 column).

So what is missing is not a bigger clique somewhere. It is a clique **at every vertex**.

## 2. Main line: make the engine local

The K6 proof finds its clique where a globally optimal state sits. Nothing says where that is. Wanted:

> **Cover(t).** Every vertex of a minimum counterexample lies in a K_t.

Cover(7) ends the conjecture at 9. Cover(6) is the test case, because the K6 proof is complete and public.

**Experiment E1 (on the K6 proof as it stands).** Let S be the set of vertices in no K6 and suppose S ≠ ∅.
1. Replace `Optimal` by `OptimalIn S`: feasible, hole in S, cost minimal among feasible states with hole in S.
   Every vertex is a possible hole (criticality), so such states exist.
2. Replace `G.CliqueFree 6` by "no K6 meets S".
3. Recompile. Each failure is one of two kinds: a move whose new hole is not in S (`move_left`, `move_right`
   and what uses them), or a K6 that is excluded in the original and here need not meet S.
4. The list of failures is the **frontier**: configurations in which a hole outside every K6 has a tight clique
   or a witness reaching into a K6.

Readout: if the frontier is empty, Cover(6) is proved. If it is a short list of configurations with heavy
contact to a clique, those are the ones the census of `TOWARD_BK9.md` §§9, 12(d) excludes almost entirely.
If everything is frontier, the engine does not localise and this line is dead; that is worth knowing in a day.

**Experiment E2.** The same on the K7 proof, with S the vertices in no K7. One question decides how much it
gives: does the K7 found contain the hole, or only lie near it?

**For the end (independent of E1, E2), in Lean:** Haxell's theorem at degree 3 with 8 colours (or in general);
the two mule lemmas; the grouping of cliques of size ≥ 7 into disjoint K7, K8 and K8 minus an edge. Then
Cover(7) ⇒ the conjecture at 9 is a Lean statement and only Cover(7) is open.

## 3. Second line, cheaper, in parallel: one level down

Quoted (Rabern, Thm 4.4 and Conj. 4.5): the conjecture at 9 follows from "every 8-critical graph with maximum
degree 8 is regular". The drop is in Lean (`proofs/k6-free-additions/Drop.lean`). Known: C5[K3] on 15 vertices
is the only example anyone has; any other has at least 15 vertices (argued from Gallai's theorem).
Job: classify the 8-critical graphs with maximum degree ≤ 8 on 15 and 16 vertices. Removing an independent set
leaves a 7-critical graph on at most 2·7 − 2 vertices, which Gallai's theorem makes a join, so the search is
structured. Either an irregular example appears (new, and it kills this line), or there is evidence and a
method for the conjecture.

## 4. What to stop doing

More case analysis at distance one from the K7. More low/high degree counts.

## 5. What we need to check your results

The commits with the K7 theorem and the independence bound, so they can be built on a clean runner as the K6
proof was.
