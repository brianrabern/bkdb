# Independent implementer (agent, 19 December 2026)

Brief: re-derive the case list of `research/swap/hist/K2X.md` §1 and refute the cases with a model written from
the documents alone. The agent was given `spec/` (a paraphrase of Cranston–Rabern §2 written for it, and copies
of `docs/archive/K6_REDUCTION.md`, `docs/archive/LEMMA9_AUDIT.md`, `docs/archive/K2_CLUB_LEMMA9P.md`, `research/swap/README.md`,
`SIZE_FIRST.md`, `SAFE_SLOT.md`, `hist/K2X.md`, the three Lean files and the catalogue; only the paraphrase is
kept here, the rest are files of this repository as of commit 236f3c3). It was not given `hist.py`, `k2x.py`
or any log.

`REPORT.md` is its final report, unedited. (Its item "Incident": the main session ran `finalize_report.py` in
the agent's folder after a restart of the machine, believing the agent had stopped; the agent had not, and
regenerated the affected sections. No other process worked in that folder.)
`out/` holds its logs. Re-run: `python3 -W ignore run_stages.py` (about 9 minutes on 2 cores).

Everything in this directory is model output that no person has read.
