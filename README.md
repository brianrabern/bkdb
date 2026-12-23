# bkdb

[![Lean proof](https://github.com/brianrabern/bkdb/actions/workflows/proof.yml/badge.svg)](https://github.com/brianrabern/bkdb/actions/workflows/proof.yml)

A Lean 4 proof of the Borodin–Kostochka conjecture, with the data and the record of the search that led to it.

## The theorem

For every k ≥ 9, a finite simple graph of maximum degree at most k with no clique on k vertices has a proper
colouring with k − 1 colours.

    theorem BK9.borodin_kostochka (k : ℕ) (hk : 9 ≤ k)
        (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (hdeg : ∀ v, G.degree v ≤ k) (hfree : G.CliqueFree k) : G.Colorable (k - 1)

The original degree-nine proof, as delivered, is in [`proofs/bk9`](proofs/bk9/README.md).
[`proofs/bk9-core`](proofs/bk9-core/README.md) is the same proof trimmed to what the final theorem uses, plus the
step from degree nine to every degree. The theorem above is proved there. It is checked by the Lean kernel, with
no `sorry` and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

    cd proofs/bk9-core && lake exe cache get && lake build && lake env lean Audit.lean

The proofs were found and formalised with AI agents at the direction of
[brianrabern](https://github.com/brianrabern) and [cvlessis](https://github.com/cvlessis).

Also in Lean, in [`Consequences.lean`](proofs/bk9-core/Consequences.lean) and [`Sharp.lean`](proofs/bk9-core/Sharp.lean):
the usual form χ ≤ max{ω, Δ − 1}; Cranston and Rabern's Conjecture 1 for every Δ ≥ 9; Reed's conjecture when
ω ≥ Δ − 4 and Δ ≥ 9; Brooks' theorem alongside; and that nine cannot be lowered.

A second Lean proof, [Three edges are not enough](proofs/book/README.md), proves
the same theorem as [`ThreeEdges.book`](proofs/book/BookProof.lean). It shares local lemmas
and the higher-degree reduction with `bk9-core`. The [moving nine](proofs/book/ROTATION.md)
finishes the argument at nine. Read the [paper](proofs/book/manuscript/paper.pdf),
the [four-page proof skeleton](proofs/book/manuscript/paper-skeleton.pdf)
or the [annotated exposition](proofs/book/manuscript/book.pdf).
[LaTeX sources and build instructions](proofs/book/manuscript/README.md) are included. Run `proofs/book/check.sh` to check this proof.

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

Related work: Hongyang Wang's proof on paper came first. It has been public since 20 December 2026:
[Zenodo, doi:10.5281/zenodo.25456630](https://doi.org/10.5281/zenodo.25456630) (posted 16:28 UTC) and
[arXiv:2612.33470](https://arxiv.org/abs/2612.33470) (submitted 16:43 UTC).

## Licence
Apache-2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE). Landon Rabern's graph data in `data/rabern_graphdata/` is
not covered; the notice says where it comes from.

## Provenance
Rabern graphdata semantics were read from WebGraphs/Console/FindChoosables.cs (github.com/landon/WebGraphs).
Landon Rabern's repositories are archived as git bundles in ../landon_archive/.
