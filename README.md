# bkdb — Borodin–Kostochka research database

Data, evidence and Lean proofs for the Borodin–Kostochka conjecture.

## The theorem

For every k ≥ 9, a finite simple graph of maximum degree at most k with no clique on k vertices has a proper
colouring with k − 1 colours.

    theorem BK9.borodin_kostochka (k : ℕ) (hk : 9 ≤ k)
        (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (hdeg : ∀ v, G.degree v ≤ k) (hfree : G.CliqueFree k) : G.Colorable (k - 1)

The proof is in [`proofs/bk9-core`](proofs/bk9-core/README.md). It is checked by the Lean kernel, with no `sorry`
and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

    cd proofs/bk9-core && lake exe cache get && lake build && lake env lean Audit.lean

The proofs were found and formalised with AI agents at the direction of
[brianrabern](https://github.com/brianrabern) and [cvlessis](https://github.com/cvlessis).

## What else is here

* [`proofs/`](proofs/): the degree-nine proof as delivered (`bk9`) and the earlier steps, K₆ (`k6-free`) and
  K₇ (`k7-minimum`), each with its own README and `verify.sh`.
* [`claims.json`](claims.json) and [`docs/STATUS.md`](docs/STATUS.md): the ledger of claims and the log of the search.
* [`docs/DATABASE.md`](docs/DATABASE.md): the database of reducible configurations, its commands and conventions.
* [`docs/LANDON_TRACE.md`](docs/LANDON_TRACE.md) and [`docs/LITERATURE.md`](docs/LITERATURE.md): where the ideas
  come from.
* [Konigsberg](https://github.com/brianrabern/konigsberg): the research harness; its workflows rebuild these Lean
  packages on clean runners.

Related work: Hongyang Wang's preprint [arXiv:2612.33470](https://arxiv.org/abs/2612.33470) gives a proof on paper.

## Provenance
Rabern graphdata semantics were read from WebGraphs/Console/FindChoosables.cs (github.com/landon/WebGraphs).
Landon Rabern's repositories are archived as git bundles in ../landon_archive/.
