# Three edges are not enough

[Complete proof](book.pdf) · [Proof skeleton](skeleton.pdf) · [Lean theorem](../BookProof.lean) · [Formal audit](../BookAudit.lean)

The [manuscript](book.tex) follows the second proof of Borodin–Kostochka in bkdb. The first ten sections give the argument. Appendices A and B supply the local colouring tests and the critical density theorem. Appendix C maps the exposition to Lean, records the treatment of the initial filling, and gives credits. The source links point to revision [e3e25de](https://github.com/brianrabern/bkdb/tree/e3e25def3e80efa27ac98379c74ecfb4031080b3/proofs/book).

The [skeleton](skeleton.tex) is a separate derivation. Each line carries its justification. Decimal numbers indicate subproofs. The last page indexes lemmas A–L by section of the paper.

Build both documents in this directory with a TeX Live installation containing pdfLaTeX, Palatino, TikZ and latexmk.

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode book.tex skeleton.tex
```

Keep both PDFs in one folder for the links between them. The Lean checker runs separately with [check.sh](../check.sh). It checks the formal theorem and its dependencies. The explanatory text has not been machine verified.
