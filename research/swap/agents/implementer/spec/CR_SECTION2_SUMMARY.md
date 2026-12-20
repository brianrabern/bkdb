# Cranston–Rabern, "Graphs with χ = Δ have big cliques" (arXiv 1305.3526), Section 2: summary

A paraphrase for orientation, not a quotation. Where it matters, check against the paper.

Setting. G vertex-critical with χ(G) = Δ(G) = 1 + Σ r_i. A partition of V(G) into parts P_1..P_s with a
designated part j and a designated vertex v in P_j is an (r_1..r_s)-partition if χ(G[P_i]) = r_i for i ≠ j and
χ(G[P_j] − v) ≤ r_j. (The paper assumes every r_i ≥ 3. This project uses r = (3,3,2) at Δ = 9 and argues which
lemmas survive; see LEMMA9_AUDIT.md and SIZE_FIRST.md.)

Minimum partition. σ(P) = number of edges inside parts, not counting the edges at v inside P_j. Minimise σ, then
d_{P_j}(v) − r_j. (This project uses the "size-first" potential instead: |P3| maximum first, then σ.)

Active component: the component of G[P_j] containing v. Move: u in the active component, i ≠ j with
d_{P_i}(u) = r_i; u goes to P_i and becomes the designated vertex, i the designated part.

Lemma 4 (P minimum). (1) The active component is K_{r_j+1} (for r_j = 2: K3 or an odd cycle, by Brooks).
(2) For u in the active component and i ≠ j with d_{P_i}(u) = r_i, G[P_i + u] has a K_{r_i+1} component through u
(for r_i = 2: an odd cycle that is a whole component). (3) If u has at least d_{P_i}(u) + 1 − r_i neighbours in one
component D of G[P_i], then χ(G[D + u]) = r_i + 1. (5) d_{P_i}(u) ≤ r_i + 1 for u in the active component, i ≠ j.

Lemma 5(a) (colouring only). If u is the vertex left out and part i is r_i-colourable, u has at least r_i
neighbours in one component of that part whose chromatic number is r_i.

Lemma 6 (clubs R, S full, R_t active). (a) u in R_t with at least 2 neighbours in S_t is complete to S_t.
(b) with the extra hypothesis on v in S_t, v is complete to R_t.

Clubs. The club of a component X tracks it through the sequence: it loses the vertex that leaves when X is
active and gains the vertex whose arrival makes it active. Rules of the sequence: every vertex moves at most once;
consecutive active components are not joined (complete to each other).
Lemma 9. Under those rules a club (of a part with r ≥ 3) is active at most 3 times.
