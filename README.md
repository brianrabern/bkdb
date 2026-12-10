# bkdb — Borodin–Kostochka (Δ = 9) research database

Goal: every number we would put in a paper can be regenerated and re-checked from this repo with one command.

**Start here:** `docs/STATUS.md` (findings, milestone ladder M0–M6, rules of evidence, known traps, plan) and
`claims.json` (the ledger). Current headline (Dec 2026): χ = Δ = 9 ⇒ K6 is *argued*, with one open gap
(Lemma 9′ for path clubs); the 7-mules-with-α ≤ 3 result is *computed*; full BK has no viable route.
Research scripts and runs from Oct–Nov are in `research/` (see `research/README.md`, which also lists assets not yet here).

## Layout
    schema.sql            tables: sources, graphs, configs, censuses, census_members, runs, claims
    claims.json           the claims ledger (edit by hand; status: proved / argued / computed / open / dead-end / computer-verified / evidence /
                          conjecture / known / unsourced / retracted)
    data/                 raw inputs (append-only):
      catalogue/          our d1-AT minimal graphs (6–9 v), orbit14 killers
      rabern_graphdata/   Landon Rabern's graphdata sets (AT/offline/online/2fold/3fold) + source COMMIT
      census/             neighbourhood censuses (input lists)
      logs/               run logs + the script version that produced them
    bkdb/                 python package (networkx, stdlib sqlite3)
    bk.sqlite             DERIVED — rebuild any time; not the source of truth
    docs/STATUS.md        status + handoff (snapshot of the Claude Doc)
    research/             Oct–Nov research scripts, runs, SAT witnesses

## New machine
    git clone https://github.com/brianrabern/bkdb.git && cd bkdb && bash scripts/setup.sh    # ~5 min
    . .venv/bin/activate
    bash scripts/run.sh exact          # background job, kept awake, log in logs/
    bash scripts/run.sh gr2 3 8        # (copy gr2state_c3_r8_89.jsonl into the repo root first to resume)

## Sharing results between machines
Jobs write bk.sqlite and, on completion, `data/results/*.jsonl` (sorted text).  Commit + push those; another machine
pulls and runs `bkdb build`.  Certificates are re-mapped to the local labelling and re-verified by `bkdb verify`.
Run `bkdb export` by hand after an interrupted job.  Split one job across machines with `--shard i/n`.

## Commands  (inside the venv; or `export PYTHONPATH=.` and `bkdb ...`)
    bkdb build                                 # rebuild bk.sqlite from data/ + claims.json   (~30 s)
    bkdb verify                 # find + independently check an AT witness for every AT config
    bkdb stats
    bkdb census-rerun deg9-nbhd-omega5-v1 deg9-nbhd-omega5-v2
    bkdb kills '<graph6>'       # does G contain a reducible configuration? (which one, where)
    bkdb lookup '<graph6>'
    bkdb claims [--status proved]
    python3 tests/test_at.py

From a script:  `from bkdb.db import library, record_run`  — use `library(con)` as THE reducibility library
(replaces ad-hoc .g6 files) and call `record_run(...)` when the computation ends.

## Conventions
* rule `d-1`: lists of size d_H(v)−1 at every vertex (all vertices treated as degree 9). Conservative: valid in any
  9-mule, since degree-8 vertices get larger lists.  rule `b-fold:b`: (b·d−1 : b) — fractional BK only, never used
  for ordinary reducibility.
* Graph identity: invariant bucket key + exact isomorphism check (`graphs.ckey`), independent of library versions.
* Certificates are stored against the stored representative labelling (`graphs.g6`).

## Trust tiers (configs.method)
| method            | certificate                      | independently checked by            |
|-------------------|----------------------------------|-------------------------------------|
| AT                | exponent vector t (cert.t)       | `at.coefficient` (different algorithm from the finder) |
| exact-choosable   | none short (Rabern exact search) | trusted-by-run; spot checks by SAT CEGAR |
| paintable         | none short (Rabern online check) | trusted-by-run                       |
| published         | citation                         | human                                |

## Provenance
Rabern graphdata semantics were read from WebGraphs/Console/FindChoosables.cs (github.com/landon/WebGraphs).
Landon Rabern's repositories are archived as git bundles in ../landon_archive/.
