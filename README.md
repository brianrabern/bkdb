# A partition proof of the Borodin–Kostochka conjecture

**[Brian Rabern](https://github.com/brianrabern) and [Chris Vlessis](https://github.com/cvlessis)**

[**Read the v3 review draft**](proofs/book/manuscript/paper.pdf) · [arXiv:2612.39535](https://arxiv.org/abs/2612.39535) · [Four-page proof skeleton](proofs/book/manuscript/paper-skeleton.pdf) · [Lean proof](proofs/book/README.md) · [Audit of the paper against Lean](proofs/book/manuscript/AUDIT.md)

**Theorem.** For every integer $k \ge 9$, every finite simple graph of maximum degree at most $k$
with no clique on $k$ vertices has a proper $(k-1)$-colouring.

The heart of the proof is the case $k=9$. Exchange vertices between two parts and try to colour each part with four colours. What happens if a new obstruction meets the remainder of an old one? In the main case we [count the cut twice](proofs/book/SHUFFLE.md#two-cuts-at-first-return), putting the replacement vertex first on one side and then on the other. Two distinct vertices of degree four must supply edges to the new vertices. We arrange that at most one can.
[The exceptional nine-vertex graph](proofs/book/ROTATION.md) leads to a list-colouring problem
on eleven vertices.

[Revised source archive](proofs/book/manuscript/bk-arxiv.zip) · [LaTeX and build instructions](proofs/book/manuscript/README.md) · [Earlier annotated edition](proofs/book/manuscript/book.pdf)

In §5 a [colouring across a bridge](proofs/book/PERSISTENCE.md#precolouring-two-vertices-outside-a-tree) proves persistence without the density theorem. In §§9–10 the [choice of neighbours](proofs/book/SIMULTANEOUS.md) and the count take place in the original witness. The proof still uses density. Following Wang’s grouping of the vertices outside four-cliques, Appendix B now ends
by counting the edges of a single cut from both sides.

Section 12 proposes a [structural conjecture](docs/HIGH_CLIQUES.md) that would let us omit
the non-Ore case. Appendix C gives the four-page proof skeleton with references to the lemmas.

## How the proof came about

Our work grew out of [Landon Rabern's papers, dissertation and research notes](docs/LANDON_TRACE.md).
We directed AI agents in developing and formalising both proofs and preparing the manuscript.

On 22 December 2026 we completed and checked our [first Lean proof of the full conjecture](https://github.com/brianrabern/bkdb/tree/c8d4eef1e4d7485fb934286d2e9fc2df88d08602/proofs/bk9-core).
Only after that verification did we learn of Wang's preprint, which he had posted on
[Zenodo](https://doi.org/10.5281/zenodo.25456630) and submitted to [arXiv](https://arxiv.org/abs/2612.33470v1) on 20 December.
Our [review of the project files and 648 recorded Codex and Claude session files](docs/WANG_MAP.md#review-of-the-agent-logs)
covered all project sessions, including Chris Vlessis's degree-nine work. We found no evidence
in these records that any agent had seen the preprint before we completed the proof.
The identifier `2612.33470` first appears in the recorded sessions when Brian Rabern pointed
the agents to the paper after verification. We regard this as strong evidence of independent discovery.

Wang counts every component that is a tree of four-cliques. [Both our Lean proofs](docs/WANG_MAP.md)
count such a component only when each four-clique lies in a five-clique of the ambient graph.
Comparing the endgames led to our
**second Lean proof**, completed on 23 December and presented in the paper above.
Wang's reverse trials and representative count helped us simplify our treatment of the exceptional
nine-vertex graph. In the other direction, our [first-return cut and path arguments](proofs/book/three-edges.pdf)
shorten Wang's endgame. The full paper also [replaces the matching step](proofs/book/SUPPORT.md).

[Timeline and checked revisions](docs/WANG_MAP.md#timeline) · [Research log](docs/STATUS.md) · [Graph data](docs/DATABASE.md)

## Check the partition proof

The theorem is [`ThreeEdges.book`](proofs/book/BookProof.lean#L146). The [Lean audit](proofs/book/BookAudit.lean)
also gives a version for arbitrary finite vertex types. It checks that the only axioms are
`propext`, `Classical.choice` and `Quot.sound` and that the earlier final theorems were not imported.

From the repository root with Lean installed, run

```sh
(cd proofs/bk9-core && lake exe cache get)
bash proofs/book/check.sh
```

## First Lean proof

[![First Lean proof](https://github.com/brianrabern/bkdb/actions/workflows/proof.yml/badge.svg)](https://github.com/brianrabern/bkdb/actions/workflows/proof.yml)

The [original degree-nine proof](proofs/bk9/README.md) and its
[trimmed version and extension to all degrees](proofs/bk9-core/README.md) are also available.
The two proofs share local lemmas and the reduction to degree nine. The first proof concludes with
`BK9.borodin_kostochka`. To check it separately, run

```sh
cd proofs/bk9-core && lake exe cache get && lake build && lake env lean Audit.lean
```

[`Consequences.lean`](proofs/bk9-core/Consequences.lean) gives the usual bound χ ≤ max{ω, Δ − 1}
for Δ ≥ 9, Cranston and Rabern's Conjecture 1 for Δ ≥ 9, Reed's conjecture when ω ≥ Δ − 4
and Δ ≥ 9, and a comparison with Brooks' theorem for Δ ≥ 9. [`Sharp.lean`](proofs/bk9-core/Sharp.lean) shows why nine cannot
be lowered.

## What else is here

* [`proofs/`](proofs/): the earlier steps, K₆ (`k6-free`) and K₇ (`k7-minimum`), and further results, each with
  its own README and `verify.sh`.
* [`claims.json`](claims.json) and [`docs/STATUS.md`](docs/STATUS.md): the ledger of claims and the log of the search.
* [`docs/DATABASE.md`](docs/DATABASE.md): the database of reducible configurations, its commands and conventions.
* [`docs/`](docs/README.md) and [`research/`](research/README.md): all notes, with an index, and the record of the
  search.
* [`docs/LANDON_TRACE.md`](docs/LANDON_TRACE.md) and [`docs/LITERATURE.md`](docs/LITERATURE.md): where the ideas
  come from.
* [Konigsberg](https://github.com/brianrabern/konigsberg): the research harness; its workflows rebuild these Lean
  packages on clean runners.

## Licence
Apache-2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE). Landon Rabern's graph data in `data/rabern_graphdata/` is
not covered; the notice says where it comes from.

## Provenance
Rabern graphdata semantics were read from WebGraphs/Console/FindChoosables.cs (github.com/landon/WebGraphs).
Landon Rabern's repositories are archived as git bundles in ../landon_archive/.
