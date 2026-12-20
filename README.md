# bkdb — Borodin–Kostochka (Δ = 9) research database

Goal: every number we would put in a paper can be regenerated and re-checked from this repo with one command.

**Start here:** `docs/STATUS.md` (findings, milestone ladder M0–M6, rules of evidence, known traps, plan) and
`claims.json` (the ledger). Current headline (19 Dec 2026): for χ = Δ = 9 ⇒ K6 every link of the chain now has an
argument or a computation (Lemma 9′ in three parts: 3-part clubs *argued*, path clubs *argued*, K2 clubs *computed*,
189 club-local cases, one implementation), and none of it is a complete Lean proof, so the chain is *argued*, not *proved* (20 December: several of its
lemmas are proved in Lean, some under explicit hypotheses; see `lean/README.md`); the
7-mules-with-α ≤ 3 result is *computed*; full BK has no viable route.

    bash scripts/verify.sh            # ledger integrity + rebuild + AT certificate sample + tests (~20 s)

| Doc | What |
| --- | --- |
| `docs/STATUS.md` | status, handoff and plan (start here) |
| `docs/K6_REDUCTION.md` | the K6 reduction: Steps 1–3 and the statement of Lemma 9′ |
| `docs/EXTERNAL_K6.md` | a complete Lean proof of K6 at Δ = 9 by another author (`cvlessis/bkdb`, `proofs/k6-free`): what it is, what was checked |
| `docs/FOR_K6_FREE.md` | notes for that proof's author: Lean additions (`proofs/k6-free-additions/`), a reading for other degrees, an order bound, what is open |
| `docs/TOWARD_BK9.md` | after K6: why that argument stops at K_{Δ−3}, what a published theorem gives for free, targets for K7 and K8 |
| `docs/WAY_FORWARD.md` | One page: the plan after the K6 theorem (make the engine local; Cover(7) ends the conjecture) |
| `docs/K2_CLUB_LEMMA9P.md` | Lemma 9′ for K2 clubs: hand reduction + the 17,376-instance computation |
| `docs/BK_K6_handoff_2026-11-08.md` | the Nov 8 step-by-step log of the K6 programme |
| `research/README.md` | Oct–Nov research code and runs, and what is still missing from the repo |

## bkdb and Konigsberg

[Konigsberg](https://github.com/brianrabern/konigsberg) is the research harness (agent loop, Lean library,
empirical tools). bkdb is the BK-specific data and evidence store: reducible-configuration catalogues with
certificates, censuses, run logs, SAT witnesses, and the claims ledger. Konigsberg should read bkdb, not
duplicate it: its ledger entries for BK cite bkdb claim slugs and files, and new BK computations land here
as data with certificates. The Lean statements of the milestones (M0–M6) belong in Konigsberg.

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

## Provenance
Rabern graphdata semantics were read from WebGraphs/Console/FindChoosables.cs (github.com/landon/WebGraphs).
Landon Rabern's repositories are archived as git bundles in ../landon_archive/.
