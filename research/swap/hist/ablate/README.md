# What carries the K2 computation (19–20 December 2026)

Scripts run once each, by the author, on the engine of `../K2X.md` §11. Results: `../K2X.md` §12.

| File | What it does | Output |
| --- | --- | --- |
| `round0.sh` | all 189 cases with `ROUNDS=0` (facts only), then with one fact group off (`HIST_OFF`) | `out/base_*.log`, `out/off*_*.log` |
| `noexch.py` | the same driver with the three violation searches of the CEGAR loop disabled: facts, hidden-bipartite check, K6 and catalogue cuts only. `HIST_OFF=cat` removes the catalogue as well | `out/red_*.log` (K6 + catalogue), `out/k6_*.log` (K6 only) |
| `noexch_cattally.py` | as `noexch.py`, counting which catalogue graphs were cut | `out/tally_*.json` |
| `noexch_k6witness.py` | as `noexch.py` with `HIST_OFF=cat`, recording the names of the cliques found | `out/k6w_*.json` |
| `compare_lists.py` | compares `k2x.py`'s case list with the implementer agent's | `out/compare_lists.log` |
| `joins.py` | which joins K_t ∨ H (t = 1..4, H from the graph atlas, ω small enough to avoid K6) contain no induced graph of the d1-AT catalogue | `out/joins.log`, `out/joins2.log` |

Usage of the drivers: `python3 noexch.py PAT=I ONLY=4,5,8 ROUNDS=60 TL=90` (arguments as for `k2x.py`).
The runs in `out/` were made on the round-0 survivors only (the `ONLY=` lists are in the logs).
One implementation, one run per setting; nothing here is a proof.
