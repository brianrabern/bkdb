# bkdb: the database

Moved here from the README on 22 December 2026, unchanged. Paths are relative to the repository root.

## Ledger rules (checked by `tests/test_claims.py`)
* Status words: *proved* = a complete Lean proof (kernel-checked, no `sorry`, only the axioms `propext`,
  `Classical.choice`, `Quot.sound`) of the statement as the claim gives it; a human reading is **not** required
  (rule set by the owner on 20 December 2026; before that, *proved* meant a written proof with an independent second
  reading, which also still counts). A Lean theorem with hypotheses proves exactly the conditional statement: a
  structure whose fields are assumed, or a view taken as given, is a hypothesis and must appear in the claim.
  *argued* = hand argument with no Lean proof; *computed* = machine result (say how many independent implementations in `notes`); *open*;
  *dead-end* = a route shown not to work. Older words (computer-verified, known, conjecture, ...) remain.
* Claims from this project list the repo `files` that support them (paths are checked). Nothing *proved* may depend on a weaker claim.
* A write-up may cite only ledger entries.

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
