# research/ — working code, runs and witnesses

**This folder is the record of the search, not the proof.** The proof is in [`../proofs`](../proofs). Most routes
here were abandoned; `pathclub/` and `swap/`, which hold most of the files, belong to the club argument for K₆,
which was not finished. Folders added in December 2026 are listed after the table.

Imported on 2026-12-10 from `~/bk_run` on Brian's Mac. These are the research scripts as they were run, not
packaged tools; paths inside them may assume the old `~/bk_run` layout. Status of every result is in
`../claims.json`; narrative and plan in `../docs/STATUS.md`. Pickled caches (`*.pkl`) were left out; they are
rebuilt by the scripts.

| Folder | What | Claims |
| --- | --- | --- |
| `pathclub/` | Path-club window search for Lemma 9′. `eng.py` (CP-SAT engine, independent of `window.py`), `pc.py` (instance builder), `cat.py` (catalogue matcher), `run_*.py` per refinement (refined, v2–v7), `x4.py` (stuck-K4 under the relaxed rule). Logs `*_N.log`, stderr `err*_N.txt`, SAT witnesses `*sat_*.json`. `all.txt` = first pass (285 instances). | `lemma9p-path-club` (open) |
| `descent-alpha3/` | `d7a3/gD7.py`: D7 search at α = 3 (basis of the 7-mule result); `lemB3/gB3.py`: Lemma B at α = 3 (descent route, abandoned). Logs per n. | `mules7-alpha-le-3`, `trap-descent-D7` |
| `d8-alpha4/` | D8*(ω ≤ 6, α = 4) searches for n = 25–27 (`a4/*.jsonl`; `*.timeout` = unfinished cases), K7 / forbidden-pattern tools. | `d8-alpha4-partial`, `bk-alpha-le-3` |
| `mule7/` | Independent re-implementation of the 7-mule search (`ga.py`, Glucose4, works in G directly) and a checker (`chk.py`); logs for α = 3, n = 13–16 and α = 4, n = 29. From `bk_code.tgz` (Nov 8). | `mules7-alpha-le-3`, `mules7-alpha4` |
| `reentry/` | Static re-entry test (`reentry.py`) and move-sequence simulations on known critical graphs (`sim.py`, `sim2.py`, `trace*.py`). `reentry.py` expects nauty `labelg` at `/root/bk/local/labelg`. | `trap-K7-partition` |
| `static/` | History-free static closure around an active long odd cycle (CP-SAT engine, lazy closure, independent simulator). See its README. | `static-closure-active-C5`, `minimality-single-vertex` |
| `swap/` | Swap lemmas ported from Rabern's destroy lemma (component-type invariance, two-for-one swap, Slot Lemma) with checks. | `slot-lemma`, `two-for-one-swap`, `component-types-invariant` |
| `symmetric/` | Circulant counterexample hunt at degrees 9 and 8, with logs. | `circulants-bk-deg9` |
| `alpha2-obs/` | α = 2 configurations and the core symmetry-breaking search. | — |
| `radius2/` | Radius-2 barrier / orbit CEGAR (`orbit14*.py`, `orbit_ppG.py`, `qbf_pp.py`, `killer_small.c`, `mulefilter.c`), with its own README and `LOCAL_LEMMAS.md` (Two-Block and Pair-Plus-One lemmas). Multi-GB state files were not imported. | `GR2`, `GR2-symmetric-classes` |

December 2026:

| Folder | What |
| --- | --- |
| `blockers/` | Searches used in the last stage: clique blockers, least divisions, `high_cliques.py` (SAT enumeration for `docs/HIGH_CLIQUES.md`), `ore_closure.py` (all 5-Ore graphs of maximum degree 5 by composition) |
| `bk9-map/` | Dependency graph of the degree-nine Lean proof and the script that pruned it to `proofs/bk9-core` |
| `club-k6-lean/` | The unfinished Lean development of the club argument for K₆ (was `lean/`) |
| `scripts/` | One-off scripts moved from `scripts/`: bundle searches, K7 censuses, partition and frame checks |
| `named_colours/` | Search scripts for the named-colours proposal |
| `litcheck/` | A check of one Alon–Tarsi computation from the literature |
| `orientation/`, `check_*.py` | Checks that accompany the notes on a shorter proof (`docs/TWO_PASSES.md`, `docs/STATIC_SHORT.md` and others) |

## Not yet in this repo (known to exist elsewhere)

| Asset | Where it was last seen |
| --- | --- |
| `bk_clublocal.tgz` — `window.py`, `clublocal.py`, `feeder.py`, `pipeline2.py`, data and rerun README for the 17,376-instance K2-club check | attachment in the Nov 10 chat "BK_K6 handoff Section 6" |
| `eight_mules/` | 21 Dec 2026. 8-critical graphs with maximum degree ≤ 8 (`TOWARD_BK9.md` §33): `m8_lists.py` (C5[K3] with one forbidden colour per vertex), `mule8_n15.py`, `mule8_fixed.py N K7\|W SECONDS OUT` (orders 15, 16 with a fixed subgraph), `circulants.py LO HI OUT`, `mule8_cases.py N out\|in SECONDS OUT` (K7 plus an independent triple; §35), `normal_form.py K NLO NHI SECONDS OUT` (a (K−1)-clique with at most one contact per outside vertex, K-critical; §35(c)). `[CLOSURE=1] ladder.py K N SECONDS OUT [T]` (the same with contacts fixed and the edge-addition condition; §36). `level9.py N T SECONDS OUT` (an 8-clique at level 9 with the structure of the Lean lemmas fixed; §38). Need `python-sat`. | `eight-clique-order-at-least-27`, `gadget-ladder-2026-12-21`, `c5k3-not-in-minimum-counterexample`, `mules8-order-at-most-15`, `circulants-degree-8-2026-12-21`, `mules8-order-16`, `normal-form-clique-lower-degree-2026-12-21` |
| Section 6 updates to `BK_K6_handoff.md` after Nov 8 | cloud session only (the Nov 8 version is `docs/archive/BK_K6_handoff_2026-11-08.md`) |
| Cloud-session commits to this repo after Oct 18 (sharded α = 4 runner `run_alpha4.sh`, `gK2.py`, the session's `claims.json`) | lost with the cloud sessions; the claims are re-entered in `claims.json` from `docs/STATUS.md` |
| 7-mule independent re-check results for n = 16–24, and α = 4 runs for n = 25–28 | iMac, `~/bk_run/mule7run/` (`run3.sh status`); code is `mule7/ga.py` |
| Path-club v7 run (Dec 8) logs | cloud session; only `run_v7.py` is here |
