# Oracle on the second implementation (main session, 20 December 2026)

Not the agent's work: scripts by the main session that import the agent's `../model.py`.

| File | Question | Output |
| --- | --- | --- |
| `forced.py OPTS CASE...` | with the clause "no K6" removed, is the case still infeasible; if not, which edges among the named roles hold in every solution, and their cliques | `out/st2_*.log` |
| `forced_all.py` | the same over pool vertices too (used with the stage 3a options) | `out/st3_*.log` |
| `lemmaS.py PATTERN [k/n]` | Lemma S of `docs/K2_HAND.md`: with "g2 unmoved at m2" added, is each of the 15 edges forced | `out/S_*.log` |

A forced edge is an edge of every solution of a model nobody has read; it is a lead for a hand argument and a
consistency test of one, not a proof.
