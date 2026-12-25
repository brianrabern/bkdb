# A partition proof of the Borodin–Kostochka conjecture

**Brian Rabern and Chris Vlessis**

## Revised manuscript

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source archive](bk-arxiv.zip) · [Submission metadata](ARXIV.md) · [Audit against Lean](AUDIT.md)

Since [arXiv v1](https://arxiv.org/abs/2612.39535v1), §4.3 uses a single maximum, §9 constructs the board at any position in the sink and grows paths greedily, and Appendix B ends with a cut count. The [comparison of the three Lean proofs](../../../docs/WANG_LEAN.md) explains which idea comes from Wang’s formalization.

The 35-page paper gives the proof in Sections 1–11. Section 12 asks whether the [structure of the degree-five vertices](../../../docs/HIGH_CLIQUES.md) would let us omit the non-Ore case. Appendices A and B prove the local coloring tests and the density estimate. Appendix C (pp. 31–34) lays out the argument in 25 numbered steps with a key to the lemmas.

The same derivation is available as a [four-page handout](paper-skeleton.pdf) ([LaTeX](paper-skeleton.tex)). The [audit](AUDIT.md) maps the earlier manuscript to Lean by source line and records the changes to the exposition.

## Annotated edition · *Three edges are not enough*

[Complete proof](book.pdf) · [Proof skeleton](skeleton.pdf) · [Lean theorem](../BookProof.lean) · [Formal audit](../BookAudit.lean)

The [manuscript](book.tex) follows the second proof of Borodin–Kostochka in bkdb. The first ten sections give the argument. Appendices A and B supply the local colouring tests and the critical density theorem. Appendix C maps the exposition to Lean, records the treatment of the initial filling, and gives credits. The source links point to revision [1264a93](https://github.com/brianrabern/bkdb/tree/1264a9301a30fd9bcdb41c44a7c5c96097e99572/proofs/book).

The [skeleton](skeleton.tex) is a separate derivation. Each line carries its justification. Decimal numbers indicate subproofs. The last page indexes lemmas A–L by section of the paper.

## Building the PDFs

Build all four documents in this directory with a TeX Live installation containing pdfLaTeX, Palatino, TikZ and latexmk.

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex paper-skeleton.tex book.tex skeleton.tex
```

To check the handout against Appendix C and rebuild the archive, run `python3 package_arxiv.py` after compiling the paper. The script checks both the derivation and the lemma numbers using `paper.aux`. The archive includes only `paper.tex`, which compiles by itself.

Keep each handout beside its paper for the local links. The Lean checker runs separately with [check.sh](../check.sh). It checks the formal theorem and its dependencies. The explanatory text has not been machine verified.
