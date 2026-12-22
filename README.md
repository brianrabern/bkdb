# bkdb — Borodin–Kostochka (Δ = 9) research database

Goal: every number we would put in a paper can be regenerated and re-checked from this repo with one command.

**Borodin–Kostochka at maximum degree nine.** Every finite simple graph of maximum
degree at most nine without a nine-clique has a proper eight-colouring.
The [Lean proof](proofs/bk9/README.md) includes an independent statement audit and
three proof replays. See the [A353 v2 manuscript](proofs/bk9-candidates/A353-v2.pdf)
and the [guide to the formal argument](proofs/bk9/README.md#review-the-argument).

**Every minimum-order counterexample to BK at degree nine contains a K₇.**
The [K₇ proof](proofs/k7-minimum/README.md) compares a counterexample with every smaller
graph of maximum degree at most nine with no K₉, including those with a K₇ or K₈.
The K₇ reduction narrows the minimum-order argument to clique numbers seven and eight.

**K₆ at degree nine (M2).** Every finite simple graph of maximum degree at most nine
with no K₆ is eight-colourable. In particular, χ = Δ = 9 forces a K₆.
The [Lean proof and manuscript](proofs/k6-free/README.md) by cvlessis use a (5,3) partition.
The [club argument](lean/README.md) uses a (3,3,2) partition and is still incomplete in Lean.

See [the status and plan](docs/STATUS.md) and [the claims ledger](claims.json).
The 7-mule classification for α ≤ 3 has status *computed*.

    bash scripts/verify.sh            # ledger, database, certificates and tests
    bash proofs/bk9/verify.sh         # degree-nine theorem, axiom audit and three proof replays
    bash proofs/k6-free/verify.sh     # Lean build, axiom audit and three proof replays
    bash proofs/k7-minimum/verify.sh  # minimum-order theorem, axiom audit and three proof replays

Before the first build, run `lake exe cache get` in the chosen proof directory.
Each package includes its own Lean sources and pinned dependencies.

| Doc | What |
| --- | --- |
| `docs/STATUS.md` | status, handoff and plan (start here) |
| `docs/K6_REDUCTION.md` | the K6 reduction: Steps 1–3 and the statement of Lemma 9′ |
| `docs/EXTERNAL_K6.md` | source and independent checks of the [K₆ proof](proofs/k6-free/) |
| `docs/FOR_K6_FREE.md` | notes for that proof's author: Lean additions (`proofs/k6-free-additions/`), a reading for other degrees, an order bound, what is open |
| `docs/TOWARD_BK9.md` | after K6: why that argument stops at K_{Δ−3}, what a published theorem gives for free, targets for K7 and K8 |
| [Disjoint cliques](proofs/k8-disjoint-six/README.md) | Each eight-clique in a minimum-order BK9 counterexample has a vertex-disjoint six-clique |
| [Seven degree-nine vertices](proofs/k7-edge-maximum/README.md) | Strengthened seven-clique theorem after maximizing edges among minimum-order ties |
| [Sharp independence](proofs/sharp-independence/README.md) | Exact bound for all D ≥ 9, with equality and the obstruction at D = 8 |
| [Critical subgraphs](proofs/linear-critical-count/README.md) | Linear count for vertex-critical k-chromatic graphs of maximum degree at most k, for k ≥ 6 |
| [Degree-six branching](proofs/degree-six-branching/README.md) | Recolouring proof conditional on the published non-Ore density theorem |
| [Fractional colouring](proofs/fractional-colouring/README.md) | Bound of 9 − 22630/112121 conditional on the Edwards–King separation lemma |
| `docs/WAY_FORWARD.md` | One page: the plan after the K6 theorem (make the engine local; Cover(7) ends the conjecture) |
| `docs/PROOF_SKELETON.md` | **Start here.** The proof as a numbered skeleton: what is checked, the two open lines (Goal A, Goal B), the legal moves, what counts as progress. |
| `docs/PROOF_SKELETON_SPLIT.md` | Route 2: the candidate proof A353 v2 as a 13-line skeleton, each line tagged Lean / quoted / computed / read / open |
| `docs/BRIEF_FOR_AGENTS.md` | Brief for proof-search agents (21 December): open targets as Lean statements, lemmas by name, attempts that stop and why, the named-colours proposal |
| `docs/LITERATURE.md` | What is known and what would be new; §7 is the priority check for K6 at Δ = 9 |
| `docs/FOR_ASTRA.md` | Brief for an outside prover: the open K7 target, what is proved, sub-targets O1 and O2, how output is checked |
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
