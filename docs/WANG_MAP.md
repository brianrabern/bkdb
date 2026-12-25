# Wang's preprint and the Lean proofs: a lemma map (first pass)

23 December 2026, 08:00 PST. One reading, by statement; nothing here is machine-checked as a correspondence.

**What this is.** A table from the numbered results of Wang, "A proof of the Borodin–Kostochka
conjecture" (Zenodo doi:10.5281/zenodo.25456630; arXiv:2612.33470v1), to declarations in the two Lean proofs
of this repository: the first proof (`proofs/bk9-core`, main theorem `BK9.borodin_kostochka`) and the second
(`proofs/book`, main theorem `ThreeEdges.book`). Both proofs are kernel-checked as wholes. Neither was written
as a formalisation of the preprint, so a row says that a Lean declaration states the same thing as his lemma,
or does the same job, in the Lean proof's own vocabulary. One lemma, 3.4, has since been stated in his terms
and proved (§6a).

**What it is not.** It does not show that the preprint's proofs are correct. A lemma of his is "covered" here
only in the sense that the same statement, or a statement doing the same job, has a kernel-checked proof. To
certify one of his lemmas as he states it, it has to be stated in Lean in his terms and derived; that has
been done for Lemma 3.4 only (§6a).

See also [the comparison with Wang’s Lean release](WANG_LEAN.md) for density, support separation and two shorter arguments.

## Timeline

The authors report that they learned of Wang's preprint **after** completing their first Lean proof of the full conjecture. The dates below distinguish public posting, verification, and the authors' subsequent comparison. Dates for bkdb are Pacific time. The commit links identify the versions of the arguments, including the first version of the higher-degree step.

| Date | Record |
| --- | --- |
| 20 December 2026 | Wang posted his manuscript on [Zenodo](https://doi.org/10.5281/zenodo.25456630) at 16:28 UTC and submitted it to [arXiv](https://arxiv.org/abs/2612.33470v1) at 16:43 UTC. The [literature notes](LITERATURE.md) record the times he supplied. |
| 22 December, 14:20 | Chris Vlessis's [degree-nine Lean proof](https://github.com/brianrabern/bkdb/tree/14282775d9fd543876f60144c2921e6cb6237d28/proofs/bk9) was committed. [A353, Part IV](https://github.com/brianrabern/bkdb/blob/14282775d9fd543876f60144c2921e6cb6237d28/proofs/bk9/borodin-kostochka-nine.tex#L151-L155) already contains the counted-tree potential and five per vacancy. The [independent build](https://github.com/brianrabern/konigsberg/actions/runs/51186527803) was recorded at 14:45. |
| 22 December, 18:46 | The [unconditional theorem for every k ≥ 9](https://github.com/brianrabern/bkdb/blob/c8d4eef1e4d7485fb934286d2e9fc2df88d08602/proofs/bk9-core/AllDegrees.lean) was committed. The [successful check](https://github.com/brianrabern/konigsberg/actions/runs/51231271713) was recorded at 18:55. The [original transversal proof](https://github.com/brianrabern/bkdb/blob/c8d4eef1e4d7485fb934286d2e9fc2df88d08602/proofs/bk9-core/Transversal.lean) used three matchings and successive halvings. |
| 22 December, evening | After learning of Wang's paper, we compared the endgames. The [Ore cut](WANG_CUT.md) was committed at 20:33. The [seven-page note](../proofs/book/three-edges.pdf) followed at 21:07. It shortens the endgame using a first-return cut and paths while retaining Wang's partition lemmas. At 21:30 we [simplified the transversal proof](https://github.com/brianrabern/bkdb/commit/0c89599ef4127622a923870f8e09c44d2506cc6c) using Wang's extension count. |
| 23 December, 07:07 | We completed the [second Lean proof](https://github.com/brianrabern/bkdb/tree/e3e25def3e80efa27ac98379c74ecfb4031080b3/proofs/book). It uses ideas from Wang's reverse trials and representative count, replaces the support matching with [balanced prescriptions](../proofs/book/SUPPORT.md), and treats [the moving nine](../proofs/book/ROTATION.md). The [independent check](https://github.com/brianrabern/konigsberg/actions/runs/51367052048) was recorded at 07:45. |

## Review of the agent logs

**The authors found strong evidence that they discovered the first proof independently of Wang.**
This conclusion concerns the proof verified at [`c8d4eef`](https://github.com/brianrabern/bkdb/tree/c8d4eef1e4d7485fb934286d2e9fc2df88d08602/proofs/bk9-core).
The second proof deliberately draws on Wang's endgame.

### What the authors checked

Brian Rabern reports that the authors searched the project files, research notes, Lean sources and
**648 recorded Codex and Claude session files**. He confirms that the review covered all project
sessions, including Chris Vlessis's agent sessions for the degree-nine proof. The authors found
no evidence in these records that any agent had seen Wang's paper before the first proof was complete.

* On 22 December, research agents A and C explicitly searched for recent proofs of the
  Borodin–Kostochka conjecture. Brian inspected the results returned to both agents.
  Wang's paper appeared in neither set of results.
* No research agent and none of the seven formalisation agents referenced the preprint
  while working on the first proof.
* The first occurrence of the identifier `2612.33470` in the session records was after the
  full proof had been verified. Brian had found the paper and directed the agents to it.

### What readers can check in Git

The following searches cover tracked text at the first verified revision and the history
through the first committed comparison. They can be run from the repository root.

```sh
git grep -iI -E '2612[.]33470|25456630|Hongyang[[:space:]]+Wang' c8d4eef --
git log --reverse --oneline -S'2612.33470' 2510343 --
```

The first search returns no matches. The second identifies [`2510343`](https://github.com/brianrabern/bkdb/commit/251034325d2ddfc89e901c1cdff2d224241a1d3f),
the note on shortening Wang's Ore argument. The [original partition cost](https://github.com/brianrabern/bkdb/blob/14282775d9fd543876f60144c2921e6cb6237d28/proofs/bk9/borodin-kostochka-nine.tex#L151-L155)
is already present in the earlier degree-nine manuscript. The Git searches corroborate the
sequence of committed work. The session findings above are the authors' account of the log review.

## Reading the comparison

The table below compares mathematical statements. A match alone does not establish which argument influenced the other. In particular, today's shared Lean files include later simplifications.

**Grades.**

| Grade | Meaning |
|---|---|
| A | Same statement. Both read; they say the same thing up to notation |
| B | Close. Same content in another formulation, a special case, or the statement split into pieces |
| C | Same role. The Lean proof gets what the lemma is used for by a different argument |
| – | No counterpart identified in this pass. This is not a finding that none exists |

"By description" means only the Lean docstring or module heading was compared, not the full statement.

**The host graph.** His host is a counterexample of fewest vertices at maximum degree nine. The Lean lemmas
carry a hypothesis of the same kind in three forms: `ChildMinimal G` (files under `Proof/BK9`), `Minimum G`
and `Reverse.Minimum G`. Rows below ignore that difference.

Paths are relative to `proofs/`; `P/` is `bk9-core/Proof/`.

## 1. The theorem and Section 2.1

| His result | Lean | Grade | Note |
|---|---|---|---|
| Theorem 1.1: Δ ≥ 9 ⇒ χ ≤ max{ω, Δ − 1} | `BK9.Consequences.chromaticNumber_le_max` (`bk9-core/Consequences.lean`) | A | Derived from `BK9.borodin_kostochka` |
| Statement (1) of §2.1, for every k ≥ 9 | `BK9.borodin_kostochka` (`bk9-core/AllDegrees.lean`); `ThreeEdges.book` (`book/BookProof.lean`) | A | Two proofs |
| Nine cannot be lowered (Catlin's graph) | `BK9.Sharp.eight_fails` (`bk9-core/Sharp.lean`) | A | Same 15-vertex graph |
| §2.1: reduction to Δ = 9 | `bk9-core/Bridge.lean`, `Transversal.lean`, `Hitting.lean` | B | The current transversal argument follows §2.1. The verified 22 December version used three matchings, as detailed above. |

## 2. Section 2: cliques in a minimum counterexample

| His result | Lean | Grade | Note |
|---|---|---|---|
| Lemma 2.3, first sentence: no nine vertices whose complement has maximum degree ≤ 2 and ≤ 6 non-isolated vertices | `no_nine` (`P/BK9/MuleLemmas.lean`) | A | |
| Lemma 2.3, "one may add edges" | `add_edges` (same file) | B | By description |
| Lemma 2.4: a vertex outside an 8-clique has at most one neighbour in it | `eight_clique`, `degIn_eight_le_one` (same file) | A | Cranston–Rabern, Corollary 2.11 |
| Lemma 2.5: a triangle has at most five common neighbours | `ChildMinimal.noSix` (same file) | A | By description. Cranston–Rabern, Lemma 2.16 |
| Lemma 2.6: how 6-cliques meet; a 7-clique and a 5-clique that meet | `seven_of_four`, `classify_sixes` (`P/SixClasses.lean`); `not_two_seven_five`, `five_in_seven` (`P/LargeFive.lean`) | B | Lean: two sixes meeting in four give a seven in the union; a five meeting a seven lies in a seven and never meets it in exactly two. His wording differs |
| Corollary 2.10, first sentence | `five_in_seven` (`P/LargeFive.lean`) | B | |
| Lemma 2.8: a 5-clique cannot use a core vertex and a second vertex | `no_second_five` (`P/NoSecondFive.lean`) | B | "No second five on a core–tip edge" |
| Lemma 2.2: a repeated colour | `double_repeat` (`P/DoubleRepeat.lean`) | B | Related; not compared clause by clause |
| Lemmas 2.1, 2.7, 2.9, 2.11, 2.12; Corollary 2.10, second sentence | | – | Places to look: `P/OneMissing.lean`, `P/PairLists.lean`, `P/SixClasses.lean`, `P/OverlapF.lean` |

## 3. Section 3: the potential and exchanges at a five-clique

| His result | Lean | Grade | Note |
|---|---|---|---|
| The potential (4): α(A) + α(B) + 5·(number of vacancies), with α = e + t | `total`, `Primary` (`P/Partition/State.lean`); `cost` (`P/Partition/Insertion.lean`); `counted` (`P/Partition/Trees.lean`) | B | **Not the same potential.** `cost` is edges plus the number of tree components of four-cliques *each of which lies in a five-clique of the graph* (`Tree.node` has a field `extendsFive`; A353, Part IV says the same). Wang's t counts every tree component of four-cliques. `total` adds 5 per hole; `Primary` is a minimum of `total`. See §6a |
| Lemma 3.1: α as a maximum over packings; (2); (3) | `insertion_bound` (`P/Partition/Insertion.lean`) | B | Lean has the consequence used most (an insertion at degree ≤ 4 costs at most 4). The packing form of α was not found |
| Lemma 3.2; Lemma 3.3(3): witnesses at a primary state | `saturated`, `upper`, `omitted` (`P/Partition/Saturation.lean`) | B | By description ("saturation of every critical witness at a primary minimum") |
| Lemma 3.3(1): a vacancy has ≥ 4 neighbours on each side, a clique at 4; an open one has 5 and fills at no cost | `Primary.hole_lower`, `Primary.hole_four`, `Primary.hole_upper`, `Primary.feasible` (`P/Partition/Holes.lean`; for his potential, the same names in `bk9-core/Wang/Holes.lean`) | A | Same statement for each potential |
| Lemma 3.3(2): a releasable vertex has five neighbours on its side and a 4-clique support opposite | `Primary.opposite` (`P/Partition/Holes.lean`; for his potential, `bk9-core/Wang/Holes.lean`) | A | Same statement for each potential |
| **Lemma 3.4**, all three parts, for his potential | `BK9.V3.WangPartition.Lemma34.part1`, `part2`, `part3` (`bk9-core/Wang/Lemma34.lean`) | **Stated in his terms and proved** | See §6a. The rows below are the counterparts in the first proof, for its own potential |
| Lemma 3.4, bound (5) on the five marginals | `charge_formula`, `charge_delete` (`P/Partition/Charge.lean`) | B | See §6 below |
| **Lemma 3.4(1)**: at four contacts, the other four members are alternatives and F − v meets no other 4-clique | `Primary.nonoverlap` (`P/Partition/Overlap.lean`), `Primary.release_compare` (`P/Partition/Activation.lean`) | B | In pieces; the single sentence was not found as one theorem |
| **Lemma 3.4(2)**: at five contacts and a unique five-clique there is an alternative | `Primary.second_release` (`P/Partition/Exceptions.lean`) | B | "A second row always attains equality at a nonordinary unique five" |
| **Lemma 3.4(3)**: otherwise K6 less an edge, exactly two five-cliques, the four universal members movable of degree five | `multiple_six`, `multiple_release_iff`, `Primary.multiple_exchange` (`P/Partition/Multiple.lean`) | A | |
| Lemma 3.10: separating pairs in a critical graph of maximum degree ≤ 5 | `CriticalOn.separator_high`, `critical_degrees`, `critical_caps` (`P/PairDegrees.lean`); `PairShores.order` (`P/PairShores.lean`); `ore_split` (`P/CriticalSplit.lean`) | B | Found: non-adjacent, both of degree five, three neighbours on one shore and two on the other, equal colours forced on one shore and distinct on the other, both derived graphs critical with degree ≤ 5. Not found: exactly two components; separating pairs are disjoint |
| Lemmas 3.5 to 3.9, 3.11 | | C | See §5 |

## 4. Sections 5 to 8

| His result | Lean | Grade | Note |
|---|---|---|---|
| Theorem 5.5: adjacent releasable vertices have equal supports; no edges between potential vertices of different labels | `separate`, structure `Separated` (`book/Separation.lean`) | B | Fields `common` and `potential` are the two conclusions, in the second proof's terms |
| Kostochka–Yancey bound for 5-critical graphs, and ℓ − h ≤ 2 for non-Ore (cited, his (10)) | `CriticalOn.potential_le_five`, `CriticalOn.ore_iff`, `CriticalOn.non_ore_bound`, `CriticalOn.density_bound` (`P/CriticalDensity.lean`) | A | The preprint cites this theorem; the Lean proves it for five colours |
| Lemma 6.1: highs of degree ≤ 1 in the high graph ⇒ 5-Ore | `CriticalOn.ore_of_small_high_cliques` (`bk9-core/SmallCliquesOre.lean`); `fork` (`book/HighFork.lean`) | A | |
| Lemma 6.2 | `book/Suppress.lean`, `DetachFour.lean`, `SuppressionCensus.lean`, `HighPartition.lean` | C | Not compared statement by statement |
| Lemma 6.3: the list of 5-Ore forms | | – | Neither Lean proof uses a list (`book/OreSlack.lean`, `TerminalTip.lean`: "without a list of Ore forms"). Checked here by computation only: claim `clustered-ore-graphs-exactly-eight` |
| Lemmas 6.4 to 6.7, including the count 3(n + 1) ≤ 3n | `book/Nine*.lean`, e.g. `four_reps` (`book/NineCount.lean`) | C | The second proof's last step is reported to use his count; not compared statement by statement |
| Lemma 7.1 | `tree_shore` (`book/TreeShore.lean`) | B | By description |
| Lemma 7.2: a trial excludes missed neighbours from every witness | `reverse`, `sees` (`book/TrialLaw.lean`) | B | By description |
| Lemma 7.3 | `persists` (`book/PersistRelease.lean`) | B | By description |
| Lemmas 7.4, 7.5 | | – | |
| Lemma 7.6 | `tip_walk` (`book/TerminalTip.lean`) | C | Without the list of forms |
| Theorem 7.7 | `first_return` (`book/ThreeEdges.lean`); `book/Return.lean`, `Walk.lean` | C | A cut at the first return replaces the case analysis |
| Lemma 8.1: the kernel inequality | `CriticalOn.crossing_strict` (`P/KernelBound.lean`); `kernel` (`book/Count.lean`) | B | Lean: for lows A and highs B of a critical graph of maximum degree 5, one of them independent, e(A, B) < \|A\| + 2\|B\|. His statement is for any independent set and any set B in any 5-critical graph |
| Lemma 8.2 | `no_uncovered` (`book/ThreeEdges.lean`); `book/Count.lean` | C | A count replaces the final colouring |
| Lemma 8.3: domains, spares, qualified neighbours | `Domain.persistent`, `Domain.trial` (`book/Persistent.lean`); `Domain.qualify` (`book/Qualification.lean`) | B | By description |
| **Lemma 8.4**: a position where no test has a conflict | `separate` (`book/Exchanges.lean`) | C | See §6 |

## 5. Sections 3.4 to 5.4: labels, incidences, anchors, marks

Lemmas 3.5 to 3.9, 3.11, 4.1 to 4.8, 5.1 to 5.4, 5.6 and 5.7 were not matched one by one. Both Lean proofs do
this part of the work with their own bookkeeping: the first in `P/Partition/` (154 files: registration of
labels, protected exchanges, holes, designations), the second in `book/Vacancy*.lean`, `Labels.lean`,
`Carriers.lean`, `Supply.lean`, `Support.lean`, `HoldSets.lean`. Grade C for the block as a whole.

## 6. The two lemmas with declared AI assistance

The preprint's declaration says ChatGPT assisted with the common upper bound on the five marginals in
Lemma 3.4 and with refining the charging argument in Lemma 8.4.

**Lemma 3.4.** The bound is his (5): for a five-clique F in a completion and w in F,
min{H, 4 + k_w/2} ≤ m(w) ≤ H, where H = 3 + K − g. The Lean has an exact formula in the same place,
`charge_formula`:

    cost G L + max 1 (excess G (L \ Q) (Q.erase x)) = cost G (L.erase x) + 4 + excess G (L \ Q) Q

for a five-clique Q ⊆ L and x in Q. Here `excess G A Q` is the number of edges from Q to A minus the number of
counted tree components of A that those edges reach. On our reading that is his K − g with g counting the
trees of U that F touches (the others cancel in his H), so `excess = H − 3` and the formula reads

    m(x) = H + 1 − max{1, excess after removing x from Q},

which gives m(x) ≤ H for all five members at once, with equality exactly when the remaining four has excess at
most one. That is his upper bound with its equality case. The identification `excess = H − 3` is our reading
of two definitions, not a Lean statement. Parts (1) to (3) of the lemma are covered as in the table: (3)
exactly, (1) and (2) closely. So the content of Lemma 3.4, including the bound in question, has a
kernel-checked counterpart in the first proof.

## 6a. Lemma 3.4 in Lean, in the preprint's terms (23 December 2026, 08:50 PST)

`proofs/bk9-core/Wang/Lemma34.lean` states the three parts of Lemma 3.4 with his notions (marginal, movable,
alternative, completion, the degree of the vacancy on the side) and proves them. Kernel-checked: Konigsberg
workflow "check Wang Lemma 3.4 in Lean", run 51385664583; axioms `propext`, `Classical.choice`, `Quot.sound`.

Doing this showed that **the first Lean proof does not minimise Wang's potential**. Both are "five per
vacancy plus, on each side, edges plus the number of tree components of four-cliques", but the Lean (and
A353, Part IV) counts a tree only if each of its four-cliques lies in a five-clique of the graph, and Wang
counts all of them. So a statement about `Primary` in `Proof/Partition` is about a different minimum from
his primary states. The second Lean proof uses the same `cost` as the first.

For Lemma 3.4 the difference turned out to be harmless: in the fifteen files of `Proof/Partition` that the
lemma needs, no proof uses the extra condition, and one line supplies it. `Wang/make_fork.py` copies those
files with the condition removed, and the lemma is proved over the copy. What is assumed: α is *defined*
as e + t; his Lemma 3.1, which proves that the maximum over packings equals e + t, is not formalised. "Red
pack" in part (1) is stated as the property he attaches to it. His hypothesis d_Y(v) = 5 in part (2) is not
needed.

Whether the rest of either Lean proof goes through for his potential is not known. The condition is used
elsewhere (`Proof/Partition/CountedTransport.lean`).

**Lemma 8.4.** No Lean counterpart of the charging argument was found, and neither Lean proof uses it. The
first proof has a different endgame. The second replaces it: `separate` in `book/Exchanges.lean` proves that
one position works at once for every witness, every pair of active highs and every qualified choice, which is
the conclusion of Lemma 8.4 in the second proof's terms, by a path argument instead of a history of charges.
So the conclusion has a kernel-checked counterpart; his proof of it does not.

## 7. What this pass did and did not do

* Read: the statements of all 57 numbered results of the preprint (text extracted from the PDF), the proof of
  Lemma 3.4 and Sections 8.2 to 8.4 in full; the Lean statements named in rows graded A and B unless the row
  says "by description".
* Checked by script: every declaration named above exists in the named file at bkdb commit `5fca014`.
* Not done: stating any of his lemmas in Lean in his own terms; the rows marked –; the block in §5; a second
  reading. Grades may move in either direction when that is done.

**Done since the first pass:** Lemma 3.4 stated in his terms and proved (§6a). **Next of the same kind:**
Lemma 3.3 (the copied `Holes.lean` already has parts (1) and (2) for his potential; they need only be
restated), and Lemma 3.1, which would remove the one assumption in §6a.
