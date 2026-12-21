# A fractional colouring bound at degree nine

**Conditional Lean theorem.** Assuming the separation lemma of Edwards and King, every finite simple graph of maximum degree at most nine without a nine-clique admits a fractional colouring of cost at most

$$9-\frac{22630}{112121}\approx 8.798164483.$$

In `FractionalNine.Covers` a colouring consists of finitely many independent sets with nonnegative rational weights. Each vertex receives total weight at least one. The bound concerns the sum of the weights. It leaves the ordinary eight-colouring problem open.

[Manuscript](fractional-colouring.tex) · [Public theorem](Fractional.lean) · [Audit](Audit.lean) · [Verification script](verify.sh)

## Proof guide

| Argument | Local sources | Key declarations |
|---|---|---|
| Fractional colourings and the weighted local bound | [Reed](Fractional/Reed.lean), [Weighted](Fractional/Weighted.lean) | `Covers`, `weightedReed` |
| Exact real integrals and rational constants | [Certificate](Fractional/Certificate.lean) | `integral_table`, `rate_le_integral`, `certificate` |
| Finite distributions and predecessor sets | [Sampling](Fractional/Sampling.lean), [Event](Fractional/Event.lean), [Order](Fractional/Order.lean), [Mixture](Fractional/Mixture.lean) | `Law.mix`, `ordering`, `mixture`, `harris` |
| Independent trials and rank probabilities | [Bernoulli](Fractional/Bernoulli.lean), [Tail](Fractional/Tail.lean), [RankLaw](Fractional/RankLaw.lean) | `ber_indep`, `tail_lower`, `rankLaw` |
| Independent transversals | [Classes](Fractional/Classes.lean), [Star](Fractional/Star.lean), [WeightedIT](Fractional/WeightedIT.lean) | `IT.starLemma`, `IT.weightedIT` |
| Rational marginal probabilities | [Separation](Fractional/Separation.lean), [FourClique](Fractional/FourClique.lean) | `law_of_weight`, `fourCliqueLaw` |
| Outside selection and block completion | [Rank](Fractional/Rank.lean), [Transversal](Fractional/Transversal.lean), [Thin](Fractional/Thin.lean) | `select`, `complete`, `rates_of_selection` |
| Residual demands and induction | [Reed](Fractional/Reed.lean), [main module](Fractional.lean) | `reed_inequality`, `fractional_separated`, `fractional_nine` |

The [main theorem](Fractional.lean) has one external hypothesis. `MinimalSeparation` supplies the outside-neighbour conclusion of [Edwards–King, Lemma 7](https://arxiv.org/pdf/1206.2384#page=6) at the stated bound. The proof of this lemma lies outside the package.

**Unconditional case.** `fractional_separated` proves the same bound when every vertex outside an eight-clique has at most one neighbour in it. The proof includes the needed four-clique case of [Aharoni–Berger–Ziv](https://doi.org/10.1007/s00493-007-2086-y), using a weight reduction adapted from [Graf–Harris–Haxell, Section 2](https://arxiv.org/abs/1907.00033).

## Reproduce the checks

This package builds independently. With Git, Bash and elan available, run these commands in this directory.

~~~sh
lake exe cache get
bash verify.sh
~~~

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and records its dependencies. The script builds the source, audits the public declarations and exports the proof terms for replay by the Lean kernel, Lean4Lean and Nanoda. Nanoda permits only `propext`, `Classical.choice` and `Quot.sound`.

The axiom audit and replays cover the conditional theorem, its separated version and the supporting results. `rankLaw` and `weightedReed` have no external mathematical premises. The first proves the random-order estimate using the integral calculations, and the second supplies the weighted bound on the remaining demands.

Build the manuscript with `tectonic fractional-colouring.tex` or run `pdflatex fractional-colouring.tex` twice. The replays check the Lean terms. The prose is a separate exposition.
