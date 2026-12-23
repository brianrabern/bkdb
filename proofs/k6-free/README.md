# Six-cliques in graphs of chromatic number and maximum degree nine

**Theorem.** Every finite simple graph of maximum degree at most nine with no six-clique is eight-colourable. In particular, every graph with χ = Δ = 9 contains a six-clique.

The statement holds at every order. The Borodin–Kostochka conjecture at degree nine asks for a nine-clique when χ = Δ = 9. Clique numbers six, seven and eight remain outside the theorem.

## Read the proof

The [manuscript](six-cliques.tex) includes the complete argument, a correspondence between sections and Lean modules, and the bibliography. It compiles with `tectonic six-cliques.tex` or two passes of `pdflatex six-cliques.tex`. The bibliography is embedded.

The proof chooses an optimal partition into five-colourable and three-colourable parts with one vertex omitted. Exchanges force the degree-six removable vertices of a five-colour obstruction to induce a matching and isolated vertices. The key lemma proves that such an obstruction contains a six-clique when every removable vertex has degree at most six. It admits hyperedges so that many exterior constraints can be replaced by a single edge.

The [root module](BK9.lean) specialises the hypergraph lemma to graphs. The public declarations use Mathlib's own graph vocabulary.

```lean
import BK9

#check BK9.K6Free.colorable_of_cliqueFree_six
#check BK9.K6Free.colorable_of_cliqueFree_six_finite
```

The first formulation bounds each vertex degree. The second uses the cardinalities of neighbourhoods and requires only a finite vertex type. [Audit.lean](Audit.lean) checks both types explicitly.

## Reproduce the checks

Use Bash, Git and Lean's elan toolchain manager with `lake` and `lean` on the path. The [toolchain](lean-toolchain) pins Lean 4.37.0. The [Lake manifest](lake-manifest.json) pins Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and records all transitive dependency revisions.

Run from this directory. The first command retrieves the pinned dependencies and precompiled Mathlib cache. It requires network access on a fresh machine. The second builds the proof, runs the statement and axiom audit, and independently rechecks the exported proof terms.

```sh
lake exe cache get
bash verify.sh
```

For compilation alone, use `lake build`. For the audit alone after a build, use `lake env lean Audit.lean`.

The replay uses the pinned toolchain's `leanchecker`, `lean4lean` and `nanoda_bin`. Nanoda rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`. The script exits on failure and removes the temporary export on exit. Success ends with `All three proof replays passed.`

## Review by argument

| Manuscript | Lean sources | Main declarations |
| --- | --- | --- |
| §2.1. Optimal partition | [Brooks](BK9/Brooks.lean), [Partition](BK9/Partition.lean) | `Crit.clique_of_degIn_le`, `Optimal.hole_degrees` |
| §§2.2–2.4. Exchanges and the reference state | [Witnesses](BK9/Witnesses.lean), [Reference](BK9/Reference.lean) | `next_mark`, `tracked_cycle`, `referenceState` |
| §3. Four colours | [Hypergraph](BK9/Hypergraph.lean), [Return](BK9/Return.lean), [FourColours](BK9/FourColours.lean) | `exists_retInput`, `k5minus_of_retInput`, `four_colour` |
| §§4.1–4.2. Independent set and exceptional component | [Selection](BK9/Selection.lean), [OreGraph](BK9/OreGraph.lean) | `exists_xsel`, `o5_reduction` |
| §§4.3–4.4. Exterior contacts | [Contacts](BK9/Contacts.lean), [FiveColours](BK9/FiveColours.lean) | `tails_card_le_one`, `tails_single_false`, `hyperMatching` |

The two-colour argument in §3.1 uses a dual multigraph and an Euler tour. Lean proves the needed incidence properties directly. The formal verification covers the theorem statements and their dependencies. The manuscript and the question of priority require separate review.

## Degree eight

[Eight.lean](Eight.lean) proves that every finite simple graph of
maximum degree at most eight with no five-clique is seven-colourable.
It uses the four-colour lemma from the degree-nine proof above.
See [the proof and module guide](../../docs/DEGREE_EIGHT.md).
Run `bash verify-eight.sh` here to build and replay this theorem.

## Degree six (partial)

[Six.lean](Six.lean) proves necessary conditions for a triangle-free
counterexample at degree six. The [research note](../../docs/DEGREE_SIX.md)
explains the unconditional close-cycle criterion and the bounds of 138
vertices and 94 degree-six vertices using a published density input.
With the same input, [Six.Joint](Six/Joint.lean) proves five-colourability
at every order when the degree-six vertices contain no induced domino
with the two common-neighbour equalities in the research note.
[Six.Track](Six/Track.lean) and [Six.Drop](Six/Drop.lean) follow critical
subsets through the exchange sequences. [Six.Compare](Six/Compare.lean)
compares their critical subsets across runs. With the same density input,
[Six.Layers](Six/Layers.lean) proves five-colourability if the degree-six
vertices with at least five degree-six neighbours induce a bipartite graph.
Run `bash verify-six.sh` here to check the degree-six results.
