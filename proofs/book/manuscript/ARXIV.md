# Source for the v3 review draft

[Source archive](bk-arxiv.zip) · [PDF preview](paper.pdf) · [Build instructions](README.md#building-the-pdfs)

This draft revises [v2](https://arxiv.org/abs/2612.39535v2). It includes a new introduction, the bridge coloring in §5, the two cuts at first return, the local prescriptions in §9 and the direct count in §10. The abstract and page count have changed. [Previous source archive](https://github.com/brianrabern/bkdb/blob/769f168/proofs/book/manuscript/bk-arxiv.zip).

The archive contains one file, `paper.tex`. It includes both TikZ figures, all three appendices and the bibliography. Choose pdfLaTeX for compilation. The separate handout, annotated edition and Lean sources are outside the submission.

| Field | Entry |
| --- | --- |
| Title | A partition proof of the Borodin–Kostochka conjecture |
| Authors | Brian Rabern and Chris Vlessis |
| Primary category | math.CO (Combinatorics) |
| MSC 2020 | 05C15 |
| Comments | 36 pages, 2 figures. Revised exposition and a simpler first-return argument. Appendix C gives a four-page proof skeleton. Links to both Lean 4 proofs are included. |

## Abstract

```tex
We prove in Lean 4 that every finite simple graph $G$ with $\Delta(G)\ge 9$ satisfies $\chi(G)\le\max\{\omega(G),\Delta(G)-1\}$. The main step is to partition a $K_9$-free graph of maximum degree at most nine into two $4$-colorable subgraphs. We exchange vertices between the parts and ask how a new $5$-critical subgraph can meet what remains of an old one. In the main case, counting a cut twice, with the replacement vertex first on one side and then on the other, shows that two distinct vertices of degree four in the old subgraph must supply edges to the new vertices. We arrange that at most one can do so. The exceptional case reduces to a list coloring problem on eleven vertices. We obtained our first Lean proof independently of Wang. The proof given here combines ideas from his endgame with ours.
```

## Formalizations

The paper cites the [first Lean proof](https://github.com/brianrabern/bkdb/tree/c8d4eef1e4d7485fb934286d2e9fc2df88d08602/proofs/bk9-core) and the [Lean proof presented here](https://github.com/brianrabern/bkdb/tree/5336f9322b2716ae99a8f1ba6a80ed0ca5227ec0/proofs/book) at fixed revisions.
The [comparison with Wang](../../../docs/WANG_MAP.md) describes the separate verification of Lemma 3.4 and the scope of the authors’ review of the session records.
