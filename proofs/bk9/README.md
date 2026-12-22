# The Borodin–Kostochka conjecture at maximum degree nine

**Theorem.** Every finite simple graph of maximum degree at most nine that contains no nine-clique admits a proper eight-colouring.

[Main proof](Proof/BK9Proof.lean) · [Public theorem statements](BorodinKostochka.lean) · [Axiom audit](Audit.lean) · [Manuscript](borodin-kostochka-nine.tex) · [Original PDF](../bk9-candidates/A353-v2.pdf)

## Read the result

The [original statement](Proof/BK9/Basic.lean) quantifies over a finite vertex type, a simple graph and its degree and clique bounds. The Lean proof supplies that statement without additional graph-theoretic assumptions. The second formulation counts neighbours and works with a finite vertex type in any universe. It transports the graph to a finite set of integers and pulls the colouring back along the isomorphism. The caller need not supply an enumeration or decidability instances.

```lean
import BorodinKostochka

#check BK9.borodin_kostochka_nine
#check BK9.borodin_kostochka_nine_finite
#check BK9.nine_clique_of_chromaticNumber
#print axioms BK9.borodin_kostochka_nine
```

The last theorem gives the [claims ledger](../../claims.json) formulation. If the maximum degree is at most nine and the chromatic number is at least nine, the graph contains a nine-clique. The [audit](Audit.lean) spells out each conclusion in Mathlib and checks the ledger case with maximum degree exactly nine. The theorem concerns maximum degree at most nine. Extending to larger degrees is outside the scope of this package.

## Reproduce the checks

Use Bash, Git and an elan installation with `lake` and `lean` on the path. The [toolchain](lean-toolchain) pins Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and records the transitive dependency revisions. All project modules are included under [Proof](Proof/).

Run from this directory. The first command fetches dependencies and precompiled Mathlib files. It needs network access on a fresh machine.

```sh
lake exe cache get
bash verify.sh
```

The [verification script](verify.sh) builds the sources, checks the public types, prints the axioms, then exports all three proofs with their dependencies. It replays the terms with `leanchecker`, `lean4lean` and `nanoda_bin`. Nanoda permits only `propext`, `Classical.choice` and `Quot.sound`. Success ends with `All three proof replays passed.`

For a build alone use `lake build`. For the audit after a build use `lake env lean Audit.lean`. Set `LEAN_NUM_THREADS=2` before running the script to reduce parallelism.

## Review the argument

Start with [the final contradiction](Proof/BK9Proof.lean). If the theorem failed, there would be a counterexample of minimum order. From this graph, [`MovingSystem.exists_of_minimum`](Proof/InactiveSystem.lean) constructs one system of exchanges. The five inputs to [`MovingFamily.impossible`](Proof/Endgame.lean) must all hold for the **same** system. The proof passes the following lemmas to it, in order.

| Lemma in `BK9.V3.Partition.MovingSystem` | What it supplies |
| --- | --- |
| [`later_comparisons`](Proof/LaterWitness.lean) | The comparisons needed at each reachable state |
| [`label_tests`](Proof/Partition/ActualLabelTests.lean) | The label constraints for the marked case |
| [`reentry`](Proof/HistoriesReentry.lean) | The conditions for returning to an earlier configuration |
| [`display_inputs`](Proof/FramesInputs.lean) | The parent, edge and degree constraints for each occurrence |
| [`partner_unique`](Proof/PartnerUnique.lean) | Uniqueness of the partner across the family |

The contradiction excludes every minimum-order counterexample. The final two lines of `borodin_kostochka_nine` apply it to the counterexample obtained from failure of the statement.

### Guide by manuscript section

| Parts of A353 v2 | What to check | Entry points |
| --- | --- | --- |
| I–III | Local clique and colouring constraints | [One missing member](Proof/OneMissing.lean), [independent tips](Proof/IndependentTips.lean), [shared edge](Proof/WingNeighbor.lean) |
| III §4 | Density and equality for 5-critical graphs, including the non-Ore bound | [CriticalDensity](Proof/CriticalDensity.lean) |
| IV–VI | Choose a partition and put every vertex on one of the two sides | [FilledState](Proof/Partition/FilledState.lean), [CompleteClass](Proof/Partition/CompleteClass.lean) |
| VII–VIII | Select the side that retains a critical witness and control its contacts | [HistoriesChoice](Proof/HistoriesChoice.lean), [Joint](Proof/Partition/Joint.lean), [ThreeTipsJoint](Proof/ThreeTipsJoint.lean) |
| IX–XII | Exclude the static configuration and prove the witnesses are 5-Ore | [StaticColour](Proof/StaticColour.lean), [InactiveOre](Proof/InactiveOre.lean) |
| XIII–XIV | Construct a common family, prove uniqueness of partners and check the protected configurations | [InactiveSystem](Proof/InactiveSystem.lean), [PartnerUnique](Proof/PartnerUnique.lean), [FramesInputs](Proof/FramesInputs.lean) |
| XV §§1–3 | Use one assignment across the family | [Matching](Proof/Slots/Matching.lean), [FamilyMinimum](Proof/FamilyMinimum.lean) |
| XV §§4–6 | Control the order of the contracted graph and exclude the remaining cases | [SplitOrder](Proof/SplitOrder.lean), [Endgame](Proof/Endgame.lean) |

In the last step, distinguish the original witness from the graph obtained by contracting its protected pairs. The bounds on the contracted order alone give no upper bound of the same size on the original witness.

## Manuscript and scope of verification

[The LaTeX manuscript](borodin-kostochka-nine.tex) typesets the 22 December 2026 A353 v2 candidate. Compile with `tectonic borodin-kostochka-nine.tex`. Its section numbers match the [original PDF](../bk9-candidates/A353-v2.pdf), though pagination differs.

The formalization follows the argument with some changes. For example, [the one-missing-member proof](Proof/OneMissing.lean) uses list colouring, and the [5-critical density theorem](Proof/CriticalDensity.lean) supplies a result cited in the manuscript. The verification covers the Lean statements and their dependencies. Individual steps in the written argument and questions of priority require separate review.
