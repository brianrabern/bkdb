# The Lean proof of BK9: skeleton, what is classical, what is new

22 December 2026. Subject: `proofs/bk9` at `1428277` and its manuscript `borodin-kostochka-nine.tex`
(chapters I–XV). This is our reading of the manuscript, with the Lean names we could match. The Lean proof is
checked (see `BK9_MAP.md`); this page is exposition and is labelled *read*, not *proved*, where it paraphrases.

## 1. The proof in nine lines

**Claim.** Every finite graph with all degrees at most 9 and no 9-clique has a proper 8-colouring.

**Proof.**

1. Assume not. Take a counterexample G with the fewest vertices. (`exists_mule`, `Reverse.minimum_of_mule`)
2. *Local facts (I–III §3).* Every proper induced subgraph of G is 8-colourable, so in any uncoloured set a
   vertex with d uncoloured neighbours keeps at least d − 1 colours. From this: a vertex outside an 8-clique
   sees at most one of its vertices; no 6-clique is joined to three independent vertices; a triangle has at
   most five common neighbours; and a list of facts on how cliques of sizes 4 to 7 meet.
   (`Tips.one_missing`, `Tips.Display.partial_contacts`, …)
3. *Library (III §4–5).* For a 5-critical graph M put p(M) = 9|V| − 4|E|. Kostochka–Yancey: p = 5 if M is
   5-Ore and p ≤ 2 otherwise. If M has maximum degree 5, call degree-5 vertices *highs* and the others *lows*;
   then p = lows − highs, and the lows induce a Gallai forest. (`CriticalOn.density_bound`)
4. *The partition (IV–VI).* Consider triples (B, H, holes): two sides, each without a 5-clique, and
   unassigned vertices. Minimise 5·(number of holes) + edges inside the sides + a count of certain
   components. Some minimum has no holes. In it, a subgraph-minimal obstruction to 4-colouring a side (a
   *witness*) has maximum degree 5; each of its highs has exactly five neighbours on its side, all in the
   witness, and its four neighbours on the other side form a clique. (`Partition.filled_exists`)
5. *One side is stuck (VII).* Exchanges that keep the cost define a finite system of states. Exchanges started
   on opposite sides commute. So if each side could reach a 4-colourable state, the two 4-colourings would
   combine into an 8-colouring of G, against line 1. Hence on one side, H, every reachable state has a
   witness. (`Histories.compelled_exists`)
6. *The count (VIII).* Fix a reference state by two maximality choices. For every witness M,
   2·p(M) = sum of charges, and every charge is ≥ 0: a high whose clique of fellow highs and completions has
   size s pays 4 − s; a low pays 2 minus the number of outside highs it sees. That a low sees at most two
   is the main output of the exchange system. (`Partition.joint_exists`)
7. *Every witness is 5-Ore (IX–XII).* A purely graph-theoretic theorem (section 3 below) says no 5-critical
   graph of maximum degree 5 that is not 5-Ore carries such charges. So every witness is 5-Ore, and more: it
   arises from K5 by repeatedly replacing a low by two non-adjacent highs with a common triangle of lows.
   (`Static.impossible`, `Partition.Joint.witness_ore`, `witness_descent`)
8. *A matching (XIII).* A *terminal pair* is two non-adjacent highs with a common triangle of lows. Over the
   whole family of states, each vertex that can change sides has at most one partner. (`partner_unique`)
9. *The end (XIV–XV).* Using the matching and Hall's theorem, forbid some vertices so that every terminal
   pair is blocked, and minimise the number of forbidden vertices on H. At that minimum the witness, after
   contracting protected triangles, has order 5 or 9, and both are excluded by hand. Contradiction.
   (`display_inputs`, `Slots.MovingFamily.impossible`) ∎

## 2. Sizes (computed)

Standalone declarations: 4,386 theorems and 868 definitions or structures. The final statements need 3,181
of the theorems (73%). (The figures 5,623 and 4,097 in `BK9_MAP.md` also count the fields of structures.)
Dependency cones, in named results: lines 1–6 (`MovingSystem.exists_of_minimum`) 1,498; line 7
(`witness_ore`) 2,597, of which the graph-theoretic theorem alone 951 and Kostochka–Yancey 301; line 8
(`partner_unique`) 2,989; line 9 given its inputs 1,041.

## 3. What is classical, what matches Landon Rabern's tools, what is new

| Line | Nature | Relation to known tools |
|---|---|---|
| 2 | classical | These are exclusions of small subgraphs that can always be coloured from lists of size degree − 1: the method of Cranston and Rabern's work on minimum counterexamples. "One contact at an 8-clique" is our `le_one_of_eight`. The manuscript proves each by its own Hall or polynomial argument. |
| 3 | classical | Kostochka–Yancey, Gallai, Brooks. Now in Lean. |
| 4 | Rabern's frame, relaxed | The objective is the one in Rabern's partition theorem (arXiv 1202.5855) with budgets 4 + 4, relaxed twice: a side must only be free of 5-cliques, not of degree at most 4; and a vertex may stay unassigned at price 5. "The four opposite neighbours of a high form a clique" is the same phenomenon as our clique lemma (`BK9.Cut.cross_adj`). The relaxations are what make cost-preserving exchanges exist: in the unrelaxed frame with budgets 4 + 4, moving a vertex of degree 9 always raises the cost (§47). The price is that the obstruction is an arbitrary 5-critical graph of maximum degree 5 instead of a K5, so Kostochka–Yancey replaces Brooks. |
| 5 | new | Commuting exchanges on the two sides, giving one permanently obstructed side. We know no analogue in Rabern's papers. |
| 6 | new, in Rabern's style | A discharging identity between highs and lows of a critical graph, as in Kierstead–Rabern, but the bound "a low sees at most two outside highs" comes from the exchange system. |
| 7 | pure graph theory | See below. Closest relatives: Kostochka–Rabern–Stiebitz on critical graphs whose highs are independent; our classification for highs forming one clique (§47(d), `CLIQUE_HIGHS.md`). |
| 8, 9 | new | Specific to this exchange system. |

**A negative result for our earlier plan.** `BK9_MAP.md` proposed replacing the block "every witness is 5-Ore"
by the least-edges division of §47. That is not a drop-in. After line 7 the proof still uses nearly all of the
exchange system: the candidates, their nodes and pools, the labels, the cap of line 6 and both reference
states (manuscript XV §1 lists six groups of inputs). In our frame the witness is always a K5 inside a side,
which is exactly the configuration this frame forbids.

**Where 9 enters.** Not at one step. The frame needs 8 = 4 + 4 colours, so that both sides are governed by
5-critical graphs and the same density theorem. At maximum degree 8 the analogue is 7 = 4 + 3, with
4-critical witnesses on one side, and C5[K3] must survive there.

## 4. The graph-theoretic theorem of line 7

Lean: `BK9.V3.Static.impossible`, structure `Static` in `StaticData.lean`. In plain words:

> **Theorem.** Let M be a 5-critical graph of maximum degree 5, with a family of disjoint cliques (*groups*)
> of size at most 4 such that: every group contains a high; every high lies in a group; adjacent highs lie in
> the same group and a high is adjacent to all of its group; a vertex outside a group of size 4 has at most
> one neighbour in it; and every low has at most two high neighbours outside its own group. Then M is 5-Ore.

Given Kostochka–Yancey this is the same as: under these hypotheses lows − highs ≥ 3.
Both exceptional graphs of §47(d), C5[K2] minus a vertex and Γ, satisfy everything except "at most one
neighbour in a group of size 4", so that hypothesis cannot be dropped.

The case with no slack has a short proof, which is in the manuscript (IX §3). All highs lie in disjoint
4-cliques of highs and every low sees exactly two highs, in different 4-cliques; then the lows induce disjoint
cycles. By Hall choose for every cycle three high neighbours, all choices distinct. Form the bipartite
multigraph with the 4-cliques on one side, the cycles (and one private leaf per unchosen high) on the other,
and one edge per high. It has maximum degree 4, so by König it has a proper 4-edge-colouring. Colour each high
by its edge. Every 4-clique is properly coloured and every cycle sees three colours, so its lists (of size at least 2) are not all equal and the colouring extends. Hence M
is 4-colourable, a contradiction.

The general case allows up to four units of slack and takes chapters IX to XI (475 theorems of its own).
**This is the best-defined target for a shorter proof**: a single Hall–König argument with defects, or a
Gallai-tree list argument in the style of `CLIQUE_HIGHS.md`. Nothing has been proved by us here yet.

## 5. Order of work

1. Pruned package `proofs/bk9-core` (mechanical; see `BK9_MAP.md` and `research/bk9-map/prune.py`).
2. A uniform proof of the theorem of section 4.
3. Line 2 from one list-colouring lemma instead of separate arguments.
4. Lines 5, 8, 9 are the new mathematics. A shorter proof there needs a new idea, not trimming.
