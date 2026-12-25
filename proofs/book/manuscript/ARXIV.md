# Source for the revised manuscript

[Source archive](bk-arxiv.zip) · [PDF preview](paper.pdf) · [Build instructions](README.md#building-the-pdfs)

This archive includes the revisions to §§4.3, 9.2–9.3 and Appendix B since [arXiv v1](https://arxiv.org/abs/2612.39535v1). The [original archive](https://github.com/brianrabern/bkdb/blob/4791a42/proofs/book/manuscript/bk-arxiv.zip) remains available.

The archive contains one file, `paper.tex`. It includes both TikZ figures, all three appendices and the bibliography. Choose pdfLaTeX for compilation. The separate handout, annotated edition and Lean sources are outside the submission.

| Field | Entry |
| --- | --- |
| Title | A partition proof of the Borodin–Kostochka conjecture |
| Authors | Brian Rabern and Chris Vlessis |
| Primary category | math.CO (Combinatorics) |
| MSC 2020 | 05C15 |
| Comments | 35 pages, 2 figures. Appendix C gives a four-page proof skeleton. Links to both Lean 4 proofs are included. |

## Abstract

```tex
We give a proof, formalized in Lean 4, that every finite simple graph $G$ with $\Delta(G)\ge 9$ satisfies $\chi(G)\le\max\{\omega(G),\Delta(G)-1\}$. The main step is to partition a $K_9$-free graph of maximum degree at most nine into two $4$-colorable subgraphs. We do this by exchanging vertices between the parts. We choose the exchanges so that a return to an earlier $5$-critical subgraph would give an edge cut of size at most three in another $5$-critical graph. The exceptional case reduces to a list coloring problem on eleven vertices. We obtained our first Lean proof independently of Wang. The proof given here combines ideas from his endgame with ours.
```

## Formalizations

The paper cites the [first Lean proof](https://github.com/brianrabern/bkdb/tree/c8d4eef1e4d7485fb934286d2e9fc2df88d08602/proofs/bk9-core) and the [Lean proof presented here](https://github.com/brianrabern/bkdb/tree/1264a9301a30fd9bcdb41c44a7c5c96097e99572/proofs/book) at fixed revisions.
The [comparison with Wang](../../../docs/WANG_MAP.md) describes the separate verification of Lemma 3.4 and the scope of the authors’ review of the session records.
