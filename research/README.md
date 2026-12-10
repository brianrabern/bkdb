# research/ — working code, runs and witnesses (Oct–Nov 2026)

Imported on 2026-12-10 from `~/bk_run` on Brian's Mac. These are the research scripts as they were run, not
packaged tools; paths inside them may assume the old `~/bk_run` layout. Status of every result is in
`../claims.json`; narrative and plan in `../docs/STATUS.md`. Pickled caches (`*.pkl`) were left out; they are
rebuilt by the scripts.

| Folder | What | Claims |
| --- | --- | --- |
| `pathclub/` | Path-club window search for Lemma 9′. `eng.py` (CP-SAT engine, independent of `window.py`), `pc.py` (instance builder), `cat.py` (catalogue matcher), `run_*.py` per refinement (refined, v2–v7), `x4.py` (stuck-K4 under the relaxed rule). Logs `*_N.log`, stderr `err*_N.txt`, SAT witnesses `*sat_*.json`. `all.txt` = first pass (285 instances). | `lemma9p-path-club` (open) |
| `descent-alpha3/` | `d7a3/gD7.py`: D7 search at α = 3 (basis of the 7-mule result); `lemB3/gB3.py`: Lemma B at α = 3 (descent route, abandoned). Logs per n. | `mules7-alpha-le-3`, `trap-descent-D7` |
| `d8-alpha4/` | D8*(ω ≤ 6, α = 4) searches for n = 25–27 (`a4/*.jsonl`; `*.timeout` = unfinished cases), K7 / forbidden-pattern tools. | `d8-alpha4-partial`, `bk-alpha-le-3` |
| `alpha2-obs/` | α = 2 configurations and the core symmetry-breaking search. | — |
| `radius2/` | Radius-2 barrier / orbit CEGAR (`orbit14*.py`, `orbit_ppG.py`, `qbf_pp.py`, `killer_small.c`, `mulefilter.c`), with its own README and `LOCAL_LEMMAS.md` (Two-Block and Pair-Plus-One lemmas). Multi-GB state files were not imported. | `GR2`, `GR2-symmetric-classes` |

## Not yet in this repo (known to exist elsewhere)

| Asset | Where it was last seen |
| --- | --- |
| `bk_clublocal.tgz` — `window.py`, `clublocal.py`, `feeder.py`, `pipeline2.py`, data and rerun README for the 17,376-instance K2-club check | attachment in the Nov 10 chat "BK_K6 handoff Section 6" |
| `BK_K6_handoff.md` (Nov 8 + Section 6 updates) | cloud session only |
| Cloud-session commits to this repo after Oct 18 (sharded α = 4 runner `run_alpha4.sh`, `gK2.py`, the session's `claims.json`) | lost with the cloud sessions; the claims are re-entered in `claims.json` from `docs/STATUS.md` |
| 7-mule independent re-check (n = 16–24) and α = 4 runs | iMac, `~/bk_run/mule7run/` (`run3.sh status`) |
| Path-club v7 run (Dec 8) logs | cloud session; only `run_v7.py` is here |
| "Lemma 9′ for K2 clubs: proof write-up" | Claude Doc (Nov 10) |
