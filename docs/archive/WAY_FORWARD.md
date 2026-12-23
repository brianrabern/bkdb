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

## 2a. Experiment E1: done, 20 December evening (details: `TOWARD_BK9.md` §13)

* **In Lean:** the K6 proof uses "no K6" only for cliques through the hole of an optimal state. So: if Δ ≤ 9
  and G is not 8-colourable, some optimal state has its hole in a K6 (`exists_optimal_hole_in_K6`). And the
  term in |A| of the cost can be any function of |A| (`exists_weighted_optimal_hole_in_K6`). Both by scripts
  that edit a copy of the proof and rebuild it: `proofs/k6-free-additions/holefree_patch.py`, `pen_patch.py`.
* **The readout of E1 is the third one: restricting the hole does not localise.** At a hole x the inequality
  the proof needs holds against a vertex v only if the best state with hole v is no cheaper than the best with
  hole x. The engine therefore runs on the optimal holes and nowhere else. The sentence above about a frontier
  with heavy contact was too hopeful and is withdrawn.
* **What to do with it.**
  1. Run the two scripts, adapted, on the K7 proof (ten minutes if it has the same shape). Expected: a K7
     through an optimal hole, for every term in |A|.
  2. The cover question in its new form: is every vertex an optimal hole for some admissible cost? The
     admissible costs are at least all 2e(A) + 2e(R) + w(|A|); other splits (4,4), (6,2), (3,3,2) give more.
     For which costs does the proof still build is a mechanical question (edit `cost`, rebuild).

## 2b. Without outside input: the next rung is K7, and it is past the literature (20 December, night; `TOWARD_BK9.md` §14)

* Checked: `Split.lean` gives the first step of a proof by the split 6 + 2. Either G has a K7, or an optimal
  state has a hole of degree 9 of type (7,2), and A + h contains a 7-critical set with degrees 6 or 7.
* The K6 argument does not extend: it is specific to 5 + 3. Four named steps fail at 6 + 2.
* Order of attack: (1) the tight side at two colours is an odd cycle, in Lean (short); (2) the witness with
  exactly 5 + 2 + 2 neighbours: characterise it and try to exclude it in a minimum counterexample;
  (3) marks that are triangles first, where the common-neighbour structure is a K5 at most; (4) the six-colour
  closing lemma, by the method of the five-colour lemma. Each of (2) to (4) is open.

## 2c. After the next pass (20 December, night; `TOWARD_BK9.md` §15)

Step (1) of 2b is done in Lean. Step (4) is not needed: Rabern's theorem (arXiv 1202.5855) is the closing
lemma. **What is left for K7 is one statement: at some optimal (6,2) state, the vertices with exactly seven
neighbours in A + h span no triangle.** In Lean this is `k7_or_exact_triangle`, with Rabern's theorem as a
hypothesis. Jobs, in order: (a) Rabern's theorem at χ = 7 in Lean (a published proof; long but known);
(b) the open statement, starting from the exchange lemma and the cycle of holes.

## 2d. Job (a) is done (20 December, night; `TOWARD_BK9.md` §16)

Rabern's theorem at seven colours is proved in Lean (`rabernSeven` in `proofs/k6-free-additions/Split.lean`,
run 50706628665). So `k7_or_exact_triangle'` holds with no hypothesis: **Δ ≤ 9 and not 8-colourable gives a
K7, or an 8-critical set in which every optimal (6,2) state has three pairwise adjacent vertices with
exactly seven neighbours in A + h.** One job is left for K7, job (b): exclude that triangle at one optimal
state. Starting point: each such vertex, if it can be made the hole, has its two neighbours in R at the ends
of an even path that is a whole component of G[R] (§16(d)).

## 2e. Job (b), made precise (20 December, evening PST; `TOWARD_BK9.md` §17)

At 6 + 2 the bipartite side has no triangle. So K7 follows if, at some optimal state, every vertex with exactly
seven neighbours in A + h lies in the bipartite side R₀ of one fixed optimal state. This is the first half of
the reference-state argument of the K6 proof; persistence is not needed. Open: (O1) a movable exact vertex
outside R₀ whose whole odd cycle lies outside R₀; (O2) exact vertices that cannot be made the hole (a
removable form of Rabern's theorem would settle this one). Not close: K_{Δ−3} for Δ = 10, 11, 12.

## 2f. (O2) is done (20 December, evening PST; `TOWARD_BK9.md` §18)

`k7_or_movable` (Lean, run 50715625432): the obstruction to K7 at an optimal (6,2) state is a triangle of exact
vertices that can each be made the hole, or a frame (a triangle of degree-six vertices joined to two disjoint
edges of exact vertices, all removable). What is left: exclude both at one optimal state. All vertices involved
can be moved.

## 2g. The frame is gone (20 December, evening PST; `TOWARD_BK9.md` §19)

`k7_or_movable_triangle` (Lean, run 50718030322): the only obstruction to K7 at an optimal (6,2) state is a
triangle of exact vertices each of which is the hole of an optimal state. One statement is left: at some
optimal state the movable exact vertices span no triangle; it suffices that they all lie in the bipartite side
of one fixed optimal state (§17(c), (O1)).

## 2h. Rabern's theorem for all odd colours; the bundle (20 December, night PST; `TOWARD_BK9.md` §21)

`rabern_removable`, `rabern_critical`, `bk_odd_or_high_clique` are in Lean for every tt ≥ 3; at Δ = 9 a
counterexample has four pairwise adjacent vertices of degree nine in every 9-critical subgraph. For (O1) the
clique bundle has a first possible size (ten outside vertices) and a search that can be run at it; neither
excluded nor constructed; ten outside vertices are excluded by computation. Next: n = 11 and 12 (there one vertex
of A₀ may lie outside the critical part of each A₀ + T, so the degree pattern is looser and there are more
patterns), or a proof from the three types of colouring.

## 2i. Bundle: eleven excluded, twelve running (20 December, late night PST; `TOWARD_BK9.md` §22)

`research/scripts/bundle_flat.py` refutes n = 10 and n = 11. Read n = 12 from Konigsberg run 50738888614. If twelve is
also empty, stop enumerating sizes and look for the proof: the search says the bundle fails for a reason that
does not depend on size, and the three types of colouring (§21(b)(3)) are the place to look.

## 2j. K7 at minimum order is checked; the target changes (21 December; `TOWARD_BK9.md` §23)

The external K7 theorem (minimum order) is verified on our runner. Left for the conjecture: exclude largest
clique 8, then largest clique 7, at a minimum-order counterexample. First: clique 8, with the Cranston–Rabern
results on minimum counterexamples and `Hall.lean`. The bundle search is not continued past n = 12.

## 2k. On top of the minimum-order package (21 December; `TOWARD_BK9.md` §24)

`ChildMinimal` is the mule hypothesis of Cranston and Rabern, so their Section 2 is a list of ready-made
targets. Done in Lean: Lemma 2.3 (`add_edge`), Lemma 2.5 at k = 9 (`no_two_over_seven`). Next, in order: 2.6,
2.7, 2.8–2.10, Corollary 2.11 (needs part of their Section 3 on d₁-choosable graphs), then 2.14–2.15
(identifications). Each is a stated lemma with a written proof: good work for parallel agents, each ending in
one named theorem in `proofs/k7-minimum-additions/`. The open part after 2.11 is the sparse 8-clique.

## 2l. Corollary 2.11 is done; what the 8-clique problem now is (21 December, midday PST; `TOWARD_BK9.md` §25)

In Lean: an outside vertex sees at most one vertex of an 8-clique (`le_one_of_eight`), 8-cliques are disjoint,
and a minimum counterexample can be taken with its degree-8 vertices forming a clique (`exists_low_clique`).
The route was shorter than Lemma 2.10: give the vertex x two added edges to both outside neighbours of some q
it does not see, so that q does not see the colour of x.

For agents: **do not spend more time on reductions that delete an 8-clique and add edges at its neighbours when
those neighbours span no edges between parts and all have degree 9.** §25(d) shows that no such reduction can
work (parts + matching is bipartite). Worth doing, bounded: the reducible patterns of §25(d).1
(edges between parts, or a degree-8 neighbour), each ending in one named theorem. Needing a new idea: the
independent case, and largest clique 7.

## 2m. After the six branches (21 December, afternoon PST; `TOWARD_BK9.md` §26–27)

All six external packages are merged. "At most one neighbour in an 8-clique" exists twice (theirs for mules,
ours for minimum order). Six further attacks on the two open boxes are written down in §27 with the reason each
stops. Before any new round: fetch every remote branch first, and read §27.

Open, unchanged: no 8-clique; no minimum counterexample with largest clique 7. Sufficient, new: a
vertex-critical 9-chromatic graph with maximum degree 9 and no K9 has at least eight vertices of degree 8.

## 2n. Two directions closed as routes (21 December, afternoon PST; `TOWARD_BK9.md` §28)

- The ladder "a k-clique outside every 8-clique" finishes at k = 9, but its rung k = 8 is the exterior form of
  "largest clique 7 is impossible". It does not avoid the other open box.
- "At least eight vertices of degree 8" is equivalent to the conjecture at Δ = 9.

Tools added for anyone working on top of `proofs/k7-minimum`: `minimum_of_le` (uncolourable spanning subgraphs
are again minimum counterexamples) and `clique_meets_eight` (cliques of four or more vertices are inside an
8-clique or disjoint from it).

## 2o. Brief, priority check, and one new proposal (21 December, late afternoon PST; `TOWARD_BK9.md` §29)

- `docs/archive/BRIEF_FOR_AGENTS.md`: the open targets as Lean statements, the lemmas available by name, eleven
  attempts with the reason each stops, and the proposal below.
- `docs/LITERATURE.md` §7: K6 at Δ = 9 is the Δ = 9 case of Cranston–Rabern's Conjecture 1; three sources
  from 2015–2026 give K5 as the state of the art; no claim of K6 found. Mozhan 1983 not seen.
  `sharp-independence` is covered for D ≥ 11 by a November 2026 preprint and is new for D = 9, 10.
- **Proposal: prove a stronger statement.** Named colours (NC): for Δ ≤ 9 and no K9, any proper partial
  8-colouring c of vertices of degree ≤ 8 can be avoided everywhere by a proper 8-colouring. With c empty
  this is the conjecture. Under NC as induction hypothesis an 8-clique with non-adjacent contact pairs is
  removed in one step (give its vertices named colours and forbid each name at the two contacts), which is
  the case where every earlier reduction stops. d₁-reducibility carries over unchanged. Cost: NC has to be
  proved with c present. Evidence: no counterexample among about 200 small tight graphs, every c checked;
  two neighbouring statements are false (several forbidden colours per vertex; non-independent classes).
  Status: conjecture.

First tests: refute NC with designed graphs; rerun the 6-clique exchange proof with a forbidden colour
treated as one extra neighbour that never moves.

## 2p. Named colours: the absorption step is in Lean; Rabern's tools apply (21 December, evening PST; `TOWARD_BK9.md` §30)

- **Lean, conditional** (`proofs/k7-minimum-additions/Named.lean`): if the named-colours statement holds
  below the order of a minimum counterexample, every 8-clique has a vertex whose two outside neighbours are
  adjacent (`adjacent_contacts`). Under the matched variant there is no 8-clique at all
  (`no_eight_of_matched`). The hypotheses are not proved.
- **No small counterexample** (computed, exhaustive): none to NC on at most 11 vertices, none to the matched
  variant on at most 10.
- **Rabern's tools** (argued, with a computed check): Brooks' theorem holds for these lists with the same
  obstruction (a complete graph with no forbidden colour), so the partition method runs unchanged for parts
  of at least three colours; in particular NC holds for K5-free graphs. d₁-reducibility is inherited.
- **Not done:** NC for K6-free graphs (needs `Split.lean` or `proofs/k6-free` redone with a forbidden colour
  counted as a fixed neighbour); "at most one neighbour in an 8-clique" for a minimum counterexample to NC.

Next Lean target: degree-choosability for lists of the form "palette, or palette minus one colour, forbidden
colours proper" (Borodin; Erdős–Rubin–Taylor, special case). Everything else in this line needs it.

## 2q. Two unconditional theorems on named colours (21 December, late evening PST; `TOWARD_BK9.md` §31)

- `named_brooks` (Lean): Brooks' theorem for lists "palette, or palette minus one colour, adjacent removed
  colours different", palettes of at least three colours. Same obstruction as Brooks.
- `named_of_cliqueFree_five` (Lean): the named-colours statement holds for graphs with no 5-clique.

The ladder for named colours now stands at K5 (proved), against K6 in general and K7 at minimum order for the
plain conjecture. Next rung: redo `proofs/k6-free` or `Split.lean` with `named_brooks` in place of Brooks'
theorem. For the matched variant a part of three colours is not safe (§31(d)).

## 2r. The named-colours line stops here (21 December, night PST; `TOWARD_BK9.md` §32)

- Added in Lean: `exterior_five`, a 5-clique outside an 8-clique at every order (under two conditions on the
  outside neighbours).
- The named-colours ladder is the "clique outside an 8-clique" ladder on the instances that matter. Its
  rungs 8 and 9 are the two open boxes.
- Rung 6 in general is not a short port: the deep lemma of the 6-clique proof cannot take a forbidden colour
  as a neighbour (three encodings tried, each breaks its degree hypothesis).
- Absorption cannot remove 8-cliques that are linked through common outside neighbours.

Verdict: correct and reusable results, no route to the conjecture. Do not put agent time into porting the
6-clique proof to lists. The remaining honest options are T7 with the exchange machinery (rung 7 of 9), a
write-up of what is proved, or a new idea for the two boxes.

## 2s. Asked for a reductio from outside: it is the one-level-down line of §3 (21 December, 16:40 PST; `TOWARD_BK9.md` §33)

Rederived, then found already recorded. Kept from the round: C5[K3] is excluded from a minimum counterexample
(argued, computed); orders ≤ 15 of the classification are done; order 16 is partly done. The job in §3 below
("classify on 15 and 16 vertices") is therefore half finished: 15 is settled, 16 lacks the K7 case (running)
and the case with neither K7 nor C5 ∨ K4, which needs the list of 7-critical graphs with maximum degree 7 on
13 vertices (`research/mule7`, `mules7-alpha-le-3`).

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
