# Landon Rabern's work in the proof of BK9

22 December 2026. The lines refer to `docs/BK9_SKELETON.md`. "Exact" means the same statement or object;
"close" means the same mechanism with changes; "method" means a shared standard technique. Sources were
checked against the papers' abstracts and the passages cited; the Lean names are from `proofs/bk9-core`.

## 1. The trace

| Where in the proof | In Landon's work | Fit |
|---|---|---|
| **Line 1.** The counterexample is taken minimal in the order "proper induced subgraph, then homomorphic image". Lean: `Mule`, `ChildMinimal`, `exists_mule`. | The *child order* and *mules*: Cranston and Rabern, arXiv 1203.5380, Definitions 3 and 4. | exact |
| **Line 2.** A vertex outside an 8-clique has at most one neighbour in it. Lean: `MuleLemmas.eight_clique`; also `no_K9_minus_edge`. | Same paper, Corollary 2.11 (stated for k-mules, k ≥ 7), from Lemma 2.10. | exact |
| **Line 2.** The *triangle bound*: a triangle has at most five common neighbours. Lean: `no_K3_join_six`, `no_K3_join_seven`, the two longest proofs in the package (344 and 321 lines). | The headline of the same paper: the conjecture is equivalent to "every graph with χ = Δ = 9 contains K3 joined to six independent vertices" (Conjecture 1.17, Corollary 2.17). The Lean lemmas prove the substantial direction at k = 9: a minimal counterexample contains no such subgraph. | exact |
| **Line 2.** No 6-clique joined to three independent vertices; separate chapters for a 5-clique with three independent completions and a 4-clique with two. Lean: `no_K6_join_three`, `IndependentTips`, `ThreeTips…`. | Same paper, Lemma 3.3: K_t joined to B can always be coloured from lists of size degree − 1, except when B is almost complete, or t = 4 and B is E3 or a claw, or t = 5 and B is E3. The cases the proof must treat by hand are exactly these exceptions. | exact for K6 with E3; explains the hard cases |
| **Line 4.** Two sides, a vertex that may stay unassigned, least number of edges inside the sides; inserting the unassigned vertex creates a 5-clique; moving a vertex of that clique to the other side, where it has exactly four neighbours, keeps the minimum, and those four neighbours then form a clique with it. | *Mozhan partitions* as set up in Cranston and Rabern, arXiv 1305.3526, Section 2: parts with Δ = 1 + Σ r_i (here 9 = 1 + 4 + 4), a distinguished vertex that may be omitted from its part, fewest edges inside parts, the active component is a clique on r_j + 1 vertices, and a *move* keeps the partition minimum. Also the objective of Rabern, arXiv 1202.5855, and the "proper (2,2)-partitions" with vertex swapping in Kostochka–Rabern–Stiebitz. | close: the Lean proof asks only that a side has no 5-clique, allows several unassigned vertices at price 5, and uses Kostochka–Yancey where Mozhan's method uses Brooks |
| **Lines 3 and 6.** High and low vertices of a critical graph; the lows form a Gallai forest; counting edges between highs and lows. | Standard in Rabern's papers with Kostochka, Stiebitz, Cranston and Kierstead. | method |
| **Line 7.** The witness is a critical graph with χ = Δ = 5; the theorem needs its highs to lie in disjoint cliques. | Kostochka, Rabern and Stiebitz, "Graphs with chromatic number close to maximum degree", Theorem 1.8: a critical graph with χ ≥ Δ = 5 whose highs are independent is K6 or O5. Same theme: Rabern, arXiv 1102.1023 (small cliques among the highs), and Theorem 2 of arXiv 1305.3526. | close: line 7 extends the case Δ = 5 from independent highs to highs in cliques |
| **Line 9.** After contraction the witness has order 5 or 9. | The two graphs are K5 and O5. O5 is K5 minus an edge xy together with a K4, two of whose vertices are joined to x and two to y; it is the first "low split" of K5 and the exceptional graph of the theorem above. | the same two graphs |
| **The bridge** from degree 9 to all degrees (`docs/BRIDGE.md`). | Rabern, "On hitting all maximum cliques with an independent set" (2011). His thesis (Arizona State, 2013) names "an extension of a method Kostochka used to reduce the conjecture to the maximum degree 9 case" as its second technique. | exact; his lemma is now in Lean in the case needed (`BK9.Hit.hitting`) |

## 2. What is not in his papers, as far as we found

* Line 5: exchanges started on the two sides commute, so one side is permanently obstructed. The nearest
  relative is the recurrence argument in Kostochka–Rabern–Stiebitz (an infinite sequence of moves in a finite
  graph).
* Lines 8 and 9: the matching of terminal pairs and the final assignment by Hall's theorem.
* The engine of line 3: the Kostochka–Yancey bound with its refinement for graphs that are not Ore, which
  appeared after his thesis.

## 3. In one paragraph

His thesis describes two techniques: an extension of Catlin's vertex shuffling, used to prove the conjecture
when the high vertices are independent, and an extension of Kostochka's reduction to degree 9. The Lean proof
is that first programme carried from "independent highs" to arbitrary highs at degree 9: the same minimal
counterexample, the same local lemmas, the same kind of partition with a moving vertex, the same critical
graphs with χ = Δ = 5, ending at the same two graphs K5 and O5. What had to be added is a sharp density
theorem that did not exist yet, one new idea about the two sides, and a long case analysis.

## 4. What this suggests for shortening

`BK9/MuleLemmas.lean` is 3,022 lines and holds ten of the twelve longest proofs of the package; its main
lemmas re-prove, for k = 9, results of arXiv 1203.5380 (Lemma 2.10, Corollary 2.11, Lemma 3.3 and the triangle
statement). A
general Lean proof of Lemma 3.3 and Lemma 2.10 would replace these case by case arguments.

## 5. The dissertation, chapter by chapter

L. Rabern, *Coloring graphs from almost maximum degree sized palettes*, Arizona State University, 2013
(copy: landon.github.io/graphdata/Papers/main_fancy.pdf). Read through a text extraction, chapters 3 to 8;
some formulas were garbled and are marked "as read". Numbers are the dissertation's.

| Dissertation | What it says | Where the proof uses the idea |
|---|---|---|
| Ch. 3 "Doing the vertex shuffle", Thm 3.1.8 | Partition into parts with budgets r_i; minimise f = Σ(edges inside V_i − r_i·|V_i|), then the number of bad components. A bad component is a clique on r_i + 1 vertices. Moving a vertex keeps f, creates a new bad component, and since the graph is finite a component must recur; the recurrence forces a rigid clique structure. | Line 4 and the engine of lines 5–6: cost-preserving moves, the 5-clique created by an insertion, and the passage to a recurrent (terminal) set of states. |
| Ch. 3, Cor. 3.1.13 and Thm 3.1.4; the graphs O_n | A vertex-critical graph with χ ≥ Δ + 1 − p whose high vertices have small cliques is K_χ or O5. For χ ≥ Δ = 5 with independent highs: K_χ or O5. As read, for χ = Δ = 9 the bound is "no 4-clique among the degree-9 vertices". | Line 7 (highs of the witness lie in cliques) and the end of line 9 (orders 5 and 9, that is K5 and O5). |
| Ch. 4, §4.1.1–4.1.3, Lemma 4.2.2 | "A simple proof of Kostochka's first stage", Haxell's independent transversals, the hitting lemma for ω ≥ (3/4)(Δ + 1), and the reduction: it suffices that no counterexample exists at 9. | The bridge. Section 3 of `BRIDGE.md` is this chapter specialised; formalising §4.1 would remove the hypothesis. |
| Ch. 5, Lemma 5.3.24, Cor. 5.3.25, Lemma 5.3.29 | K_t joined to three independent vertices can be coloured from lists of size degree − 1 exactly when t ≥ 6; the full list of exceptions for t ≥ 4 and for t = 3. | Line 2: `no_K6_join_three`; the exceptions are the cases the proof handles by hand (5-clique with three tips, 4-clique with two). |
| Ch. 7 "Mules", Def. 7.1.2–7.1.3 | Child order; a counterexample with fewest vertices and then most edges is a mule. | Line 1: `Mule`, `ChildMinimal`, `exists_mule`. |
| Ch. 7, Lemmas 7.2.3–7.2.4, 7.2.9, Cor. 7.2.10 | No K_k minus an edge; no K_r joined to (K1 + K_{k−r−1}); a vertex outside a (k − 1)-clique has at most one neighbour in it. | Line 2: `no_K9_minus_edge`, `eight_clique`. |
| Ch. 7, Lemma 7.2.17, Conj. 7.0.10–7.0.11 | For k ≥ 7 the only k-mules containing K3 joined to k − 3 independent vertices are three small exceptions with k ≤ 8; hence the conjecture is equivalent to its K3-join form at Δ = 9. | Line 2, the triangle bound: `no_K3_join_six`, `no_K3_join_seven`. |

Not used by the proof: the low-vertex results of §7.2.3, the independence-number results of §7.2.4, the
recolouring technique and the reduction to irregular graphs of Ch. 8, the probabilistic Ch. 9.

Not in the dissertation: the Kostochka–Yancey bound, exchanges on two sides that commute, the matching of
terminal pairs, the final assignment.

## 6. His proofs of Brooks' theorem, later papers, and notes on his site

Read from abstracts and text extractions on 22 December 2026; not line by line. His GitHub repository list
could not be opened from here; what follows from his site is `landon.github.io/graphdata/Papers/`.

**Proofs of Brooks' theorem.** See the [source-by-source comparison](https://github.com/brianrabern/bkdb/blob/615ec9e1c349fbdc19f125cfa5041bfd1a4b3efe/docs/BROOKS_ROUTES.md)
for the drafts on Landon's site, the seven numbered proofs in the survey,
and earlier work on moving the uncolored vertex.

| Source | The idea | In the proof of BK9 |
|---|---|---|
| [A different short proof](https://landon.github.io/graphdata/Papers/shortbrooks.pdf) and [the shorter variant](https://landon.github.io/graphdata/Papers/shortbrooks2.pdf) | Both reduce to cubic graphs, delete an induced cycle and force different colours at two outside neighbours by adding an edge. The shorter version excludes diamonds first. | The use of a large independent set in the degree reduction, and forcing different colours before extending. |
| [Yet another proof](https://arxiv.org/abs/1409.6812) | Remove a maximal independent set. Induction leaves a clique or an odd cycle. Excluding a clique minus an edge lets the same added-edge argument work at every degree. | The added-edge arguments in chapters I–III and the exclusion `no_K9_minus_edge`. |
| Dissertation §3.1.1, also Proof 5 in "Brooks' Theorem and Beyond" (2015) | Brooks by a two-part partition minimising a weight, with obstructions a clique in one part. | The partition frame of line 4 in its smallest form. |
| "Brooks' Theorem and Beyond", §§7–8 | Brooks from list colouring: a graph with lists of size its degrees is colourable unless every block is a clique or an odd cycle; kernel and Alon–Tarsi proofs. | Line 3: the lows of a witness form a Gallai forest (manuscript III §4 is this argument). |

**Later papers.**

* *Graphs with χ = Δ have big cliques* (2015): Mozhan partitions with a moving vertex. Line 4. See section 1.
* *Conjectures equivalent to the Borodin–Kostochka conjecture* (2015): mules and exclusions. Lines 1–2.
* *Beyond degree choosability* (2017): the theory of lists of size degree − 1 in general. Background to line 2; not read in detail.
* Edge bounds for list-critical graphs (with Kierstead, with Cranston; 2016–2020): counting between high vertices and the Gallai-tree components of low vertices. Same style as line 6, but these bounds are for list colouring and are weaker than what the proof needs; it needs the sharp Kostochka–Yancey bound with the gap between Ore and non-Ore graphs.
* Not used by the proof: dense neighbourhoods and the irregular case (2014), the list version for claw-free graphs (2017), (P5, gem)-free graphs (2022).

**Notes on his site.**

* `bk.pdf`, "notes on the Borodin–Kostochka conjecture", 28 February 2017. Stated goal: prove the conjecture, or else large classes. It collects the tools: exclusions by lists of size degree − 1, Reed's and Fajtlowicz's decompositions, properties of minimum counterexamples (one neighbour in a (Δ − 1)-clique; joins), sparse neighbourhoods, the kernel bound α < 2|G|/Δ, Mozhan partitions, vertex-transitive and claw-free graphs. Its open targets are special classes at Δ ≥ 9. It contains no two-part 4 + 4 partition, no density theorem for critical graphs, and no route to the full conjecture.
* `conjectures.pdf`. Conjecture 6: χ ≥ Δ ≥ 8 forces K3 joined to some graph on Δ − 3 vertices. Conjecture 7: χ ≥ Δ forces a clique on Δ − 3 vertices, listed as open for Δ in {6, 8, 9, 11, 12}. Conjecture 8: χ ≥ Δ forces a clique on Δ vertices or a clique on Δ − 4 vertices all of degree Δ.

**Consequence (ours).** The Lean theorem settles the case Δ = 9 of his Conjectures 6, 7 and 8, since a graph with χ ≥ Δ = 9 contains K9. With the bridge, the cases Δ = 11 and 12 of Conjecture 7 follow modulo the hitting lemma. The cases Δ = 6 and 8 are untouched.
