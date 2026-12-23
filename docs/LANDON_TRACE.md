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
| **The bridge** from degree 9 to all degrees (`docs/BRIDGE.md`). | Rabern, "On hitting all maximum cliques with an independent set" (2011). His thesis (Arizona State, 2013) names "an extension of a method Kostochka used to reduce the conjecture to the maximum degree 9 case" as its second technique. | exact |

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
