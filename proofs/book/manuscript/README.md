# A partition proof of the Borodin–Kostochka conjecture

**Brian Rabern and Chris Vlessis**

## Journal edition

[Paper (PDF)](paper.pdf) · [Standalone LaTeX](paper.tex) · [Proof skeleton (PDF)](paper-skeleton.pdf) · [Skeleton LaTeX](paper-skeleton.tex) · [Audit against Lean](AUDIT.md)

The journal edition opens with the partition argument and the cut inequality, and collects the formalization notes and references at the end. Its skeleton uses the numbering of the journal edition. Each source is a complete AMS article and can be compiled by itself.

The [audit](AUDIT.md) links the incoming manuscript by source line to the Lean arguments. It records the changes, the separate initial filling argument, and the sources of the main ideas. The annotated edition below predates this revision.

## Annotated edition · *Three edges are not enough*

[Complete proof](book.pdf) · [Proof skeleton](skeleton.pdf) · [Lean theorem](../BookProof.lean) · [Formal audit](../BookAudit.lean)

The [manuscript](book.tex) follows the second proof of Borodin–Kostochka in bkdb. The first ten sections give the argument. Appendices A and B supply the local colouring tests and the critical density theorem. Appendix C maps the exposition to Lean, records the treatment of the initial filling, and gives credits. The source links point to revision [e3e25de](https://github.com/brianrabern/bkdb/tree/e3e25def3e80efa27ac98379c74ecfb4031080b3/proofs/book).

The [skeleton](skeleton.tex) is a separate derivation. Each line carries its justification. Decimal numbers indicate subproofs. The last page indexes lemmas A–L by section of the paper.

## Building the PDFs

Build all four documents in this directory with a TeX Live installation containing pdfLaTeX, Palatino, TikZ and latexmk.

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex paper-skeleton.tex book.tex skeleton.tex
```

Keep each pair of PDFs in one folder for the links between them. The Lean checker runs separately with [check.sh](../check.sh). It checks the formal theorem and its dependencies. The explanatory text has not been machine verified.
