# Borodin–Kostochka at Δ = 9: findings and status

> Snapshot of the Claude Doc "Borodin–Kostochka at Δ = 9: findings and status" (doc rev 30, last edited 2026-12-09), exported to Markdown on 2026-12-10. The live doc is <https://claude.ai/artifact/AQNWS5mDnpqd3K4PMfVfQt> (private to Brian). The proof-dependency diagram is only in the live doc. Statuses here are as of Dec 8; `claims.json` is the ledger.

2026-12-08 · Brian Rabern

Start with §0, the handoff. It states the goal precisely, defines what counts as success at each step, and lists what has been tried and what is known not to work. §1–§11 hold the full findings and plans.

## 0. Handoff: start here

### Aim and what success looks like

**The aim** is to prove the Borodin–Kostochka conjecture at Δ = 9: every graph with maximum degree at most 9 and no K9 is 8-colourable. Catlin and Kostochka showed that the Δ = 9 case implies the conjecture for all Δ ≥ 9, so this is the whole problem. Equivalent forms: χ = Δ = 9 forces K9; no 9-mule exists.

**Success has three levels.** Each level includes the one before.

1. **Paper proof.** A complete written proof in which every lemma is either proved in the text or cited to a published source with the exact statement used. An expert reader (for example Dan Cranston) finds no gap.
2. **Certified computation.** Every computer step produces a certificate that an independent checker verifies: LRAT or DRAT proofs for UNSAT claims, explicit witnesses for SAT claims. At least two independent encodings agree.
3. **Formal proof.** A Lean 4 proof of the statement below against current Mathlib, with no `sorry`. `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. Any use of `Lean.ofReduceBool` (from `native_decide` or `bv_decide`) must be declared.

**Target statements in Lean.** These already exist in Konigsberg ([github.com/brianrabern/konigsberg](https://github.com/brianrabern/konigsberg), Lean 4.31 with Mathlib), stated with `sorry`. Use them as written rather than re-stating the goal:

```lean
-- formal/Konigsberg/Literature/Coloring/BorodinKostochka/Statements.lean
theorem borodinKostochka (hΔ : 9 ≤ G.maxDegree) :
    G.Colorable (max (G.maxDegree - 1) G.cliqueNum)

-- formal/Konigsberg/Literature/Coloring/BK_DischargingClosure/Statements.lean
theorem borodinKostochka_at_nine (hΔ : G.maxDegree = 9) :
    G.Colorable (max 8 G.cliqueNum)
```

The repo treats `borodinKostochka_at_nine` as a Δ = 9 milestone, deliberately kept distinct from the general campaign target. Together with Catlin–Kostochka's reduction (thesis Lemma 4.2.2, not yet formalised) it gives the full conjecture. The K6 milestone (M2) still needs a Lean statement added in the same style, for example χ = Δ = 9 ⇒ ¬ G.CliqueFree 6, using the repo's `KCritical` definition from `Konigsberg/Areas/Coloring/Basic.lean`.

**Partial success also counts.** Each rung of the milestone ladder below is a publishable theorem on its own. A future model should bank rungs in order rather than aim straight at `borodinKostochka_at_nine`.

### Milestone ladder

Each row is a precise statement with a pass condition. Statuses use the words defined in §1: proved, argued, computed, open. M2, M3, M4 and M5 together give BK. M6 is the alternative endgame.

| ID | Statement | Status (Dec 8) | Passes when |
| --- | --- | --- | --- |
| M0 | The only 7-mules with α ≤ 3 are M7,1 and M7,2 | computed; second implementation agrees to n = 15, n = 16–24 running on the iMac | both implementations agree for n = 13–24, and every UNSAT result has a checked certificate |
| M1 | Lemma 9′ for K2 clubs when every P3 active component is a triangle | argued + computed (17,376 UNSAT, one encoder) | LRAT-checked certificates from a second, independent CNF encoding; second readings of the Lemma 6(b) transfer and the Lemma 9 rewrite |
| M2a | K6 at χ = Δ = 9, conditional on every P3 active component being a triangle | argued | M1 passes, and reduction steps 1–3 and the pigeonhole step have a second reading |
| M2 | K6 at χ = Δ = 9, unconditional (Lean statement to be added to Konigsberg) | open: Lemma 9′ for path clubs | M2a plus path clubs, at success level 1 and 2 |
| M3 | No 9-mule has ω = 8 | partial: Theorem H covers α ≤ 7 | general case written up at level 1 and 2 |
| M4 | No 9-mule has ω = 7 | open | level 1 and 2 |
| M5 | No 9-mule has ω = 6 | open | level 1 and 2; with M2–M4 this is BK |
| M6 | The balanced core is empty: no twin-free, K8-free, 8-critical graph is 8-regular or has exactly one degree-7 and one degree-9 vertex | open | level 1 and 2, plus a re-checked proof that an empty core implies BK (see first tasks) |

### Rules of evidence

These rules exist because earlier sessions overclaimed and had to retract.

- **Status words.** *Proved* means a written proof has had a second reading. *Argued* means a hand argument not yet independently checked. *Computed* means a machine result, with the number of independent implementations stated. *Open* means not done. Nothing moves to *proved* on the strength of the session that wrote it.
- **Ledger.** Every claim has a `claims.json` entry with an id, statement, status, dependencies and the files that support it. A write-up may cite only ledger entries.
- **Provenance of constraints.** Every constraint in an encoding is tagged with its source: native to Cranston–Rabern, proved here, an unproved transfer, or a strategy choice. UNSAT counts as proof only if every constraint it uses is native or proved.
- **SAT and UNSAT.** UNSAT on a bounded window is evidence, not proof, unless a written lemma shows that every real history contains one of the encoded patterns (completeness) and a length bound holds (shortening). SAT is only a candidate until it is extended to a whole graph.
- **The must-fail test.** BK is false at Δ = 8: M8 = C5[K3] has χ = Δ = 8 and ω = 6. At Δ = 7, M7,1 and M7,2 play the same role. Any argument for Δ = 9 must use Δ = 9 somewhere in a way that breaks on these graphs. Before trusting a lemma, rerun its analogue at Δ = 8 or Δ = 7 and confirm where it fails. If it does not fail anywhere, the argument proves something false.
- **Refute first.** Before proving a candidate lemma, test it against the known critical graphs in bkdb and the stored SAT witnesses. A counterexample costs minutes; a wrong proof can cost weeks.
- **Independence.** A result is checked by a fresh session that has not seen the proof being produced, or by a human.

### Known traps

Each of these has already cost at least one session. Don't repeat them without a new idea.

| Trap | What happens | Source |
| --- | --- | --- |
| Descent route (BK ⇐ D7 + Lift_B) | D7 implies M7,1 and M7,2 are the only 7-mules, an open classification at Δ = 7 | Cranston–Rabern Lemma 2.16; proved here |
| D8* / D8*irr as a target | Implies M8 is the only 8-mule, an open classification that is stronger than BK | same argument; argued |
| Pushing the partition method to K7 | The guaranteed clique is 9 − max r_i. K7 needs parts (2,2,2,2), and the club lemma fails in the Δ = 7 analogue (M7,2 with r = (2,2,2)) | move-sequence simulation |
| Lemma 7 with an active P3 club | Cranston–Rabern's proof breaks, and the statement may be false. The K2-club result avoids it, so keep it that way | K2-club write-up |
| Local reducibility for re-entry | A 14-vertex static test leaves a survivor with forced edges only | static re-entry test |
| More refinement of the path-club window search | Survivors persist under v2–v7, including at the shortest club (a C5) | `bk_run/pathclub` logs |
| Relaxed move rule | Lets the process continue past exhaustion, but opens stuck-K4 cases in 3-part clubs (x4: 12 of 18 SAT) | `x4.py` |
| Assuming P3 is a union of paths and even cycles | False: a vertex split (3,3,3) can sit in P3 with P3-degree 3 | correction recorded in the handoff |
| Probabilistic methods | The best threshold is Δ ≥ 750 (Chen, arXiv 2611.05423); nothing transfers to Δ = 9 | literature |
| Class results (H-free graphs) | Many recent papers prove BK for (P6, C4)-free, diamond-free classes and so on. None bears on general Δ = 9 | literature |

### Assets

Some files exist only in past cloud sessions or in chat attachments. Collect them into one repo first (see first tasks).

| Asset | What it is | Where |
| --- | --- | --- |
| bkdb | BK research database built on Landon Rabern's graphdata; critical graphs, d1 results | [github.com/brianrabern/bkdb](https://github.com/brianrabern/bkdb); local copy `~/bk_run/bkdb` |
| claims.json | Claim ledger with statuses | latest copy was in the cloud session's bkdb; the local `bkdb/claims.json` dates from Oct 12, so check which is newer |
| BK_K6_handoff.md | Step-by-step status of the K6 programme (Nov 8, plus Section 6 updates) | cloud session; not found in `~/bk_run` |
| bk_clublocal.tgz | `window.py`, `clublocal.py`, `feeder.py`, `pipeline2.py` and data for the 17,376-instance check, with a README of rerun commands | attachment in the chat "BK_K6 handoff Section 6" (Nov 10) |
| Path-club engine | `eng.py` (CP-SAT engine, independent of `window.py`), `pc.py` (instance builder), `run_*.py`, logs and SAT witnesses | `~/bk_run/pathclub` |
| d1 catalogue | Minimal d1-choosable configurations on 6–9 vertices, plus the α = 2 configurations | `~/bk_run/catalogue/d1AT_minimal_6to9.g6`, `~/bk_run/obs/alpha2_configs.g6` |
| 7-mule re-check | Independent α = 3 search and α = 4 runs | iMac, `~/bk_run/mule7run/run3.sh` (`run3.sh status`) |
| Landon Rabern's archive | His papers, data and code | `~/bk_run/landon_archive`; [landon.github.io/graphdata](https://landon.github.io/graphdata/) |
| K2-club proof write-up | "Lemma 9′ for K2 clubs: proof write-up" | Claude Doc from the Nov 10 session |
| This doc | Findings, routes, computations, plan | §1–§11 |

**Konigsberg is the intended workbench.** [github.com/brianrabern/konigsberg](https://github.com/brianrabern/konigsberg) (public; last commit Sep 20, 2026) is Brian's open-source graph-theory research harness, with BK as its standing target. Only tools can mint claims on its ledger: Lean kernel proofs, solver certificates and checked computations. Model prose is commentary. The repo has the same rules of evidence as this section, already enforced in code.

| Part | Contents |
| --- | --- |
| `formal/` | Lean 4.31 + Mathlib, a Konigsberg library, and a literature corpus of 29 coloring entries (`formal/Konigsberg/Literature/Coloring/`), each with `Statements.lean`, `Notes.md` and `status.toml`. Formalized without `sorry`: `BK_ReducibleOfFChoosable` (a d1-choosable induced subgraph cannot occur in a counterexample), `BasicIrreducible`, `CompleteGraphKCritical`, and Rabern's first and second list bounds. Stated only: BK itself, BK at Δ = 9 with a discharging-closure lemma, Cranston–Rabern big cliques, the mules paper, claw-free BK, Rabern's hitting-max-cliques and edge-bound papers, Reed's large-Δ theorem and others |
| `empirical/` | Graphs, choosability, reducible configurations, discharging |
| `harness/` | Agent loop, tools, ledger, REPL. Modes: chat, `--until-proved` (named lemma), `--forever` (the BK campaign) |
| `ci/` | Trust gates: axiom whitelist, no `sorry`, import checks |
| `docs/handoff/` | Design notes, including `RABERN_BK_INGEST.md`, `RABERN_PORT.md`, `RESEARCH_REPO_MINING.md`, `REDUCIBLE_CONFIGURATIONS.md`, `DISCHARGING_GUIDED_SEARCH.md` and `M2_FIRREDUCIBLE.md` |

**How the work here should land in Konigsberg.**

- Each milestone (M0–M6) becomes a stated Lean entry, so progress is measured by `sorry` count, not by prose.
- The bkdb `claims.json` and the CNF/LRAT certificates go into its ledger.
- The K6 club-local search becomes an `empirical/` tool, with certificates checked in CI.

**Rabern's unfinished books.** The Konigsberg corpus cites *Basic Graph Coloring* as the source of several entries. The manuscript is in [github.com/landon/books](https://github.com/landon/books) (his fork of weekeepcompany/books; 47 of its 48 commits are his, the last on Mar 2, 2018). Its theorem labels match the Konigsberg entries exactly (`FirstListBound`, `SecondListBound`, `BasicIrreducible`, `KernelPerfectListBound`, `KostochkaYanceyKernelLemma`, `HajnalLemma`, `KostochkaCliqueGraph`). Copies are in `~/bk_run/landon_archive/books/`.

| Draft | Size | Chapters | Use here |
| --- | --- | --- | --- |
| *Basic Graph Coloring* (2018), `basic graph coloring/` | 94 KB LaTeX; compiled PDF of 33 pages, which may lag the source | Graphs; coloring vertices (basic estimates, Brooks, list coloring, prescribed list sizes); list coloring complete graphs; kernel magic; Combinatorial Nullstellensatz (AT-preserving operations); independent transversals (low-degree colour graphs, hitting all maximum cliques); vertex partitions and shuffling; coloring edges; flows and Hall's theorem | His most polished exposition of the tools behind the d1 catalogue (Nullstellensatz, AT), the hitting-set route and the shuffle method. Each chapter has historical notes |
| *Graph Coloring*, `graph coloring tools/bgt.tex` (Nov 2017) | 93 KB | An earlier version of the same book | Compare only if a proof is missing from the 2018 version |
| *graph coloring tools*, `gct.tex` (2016–17; also in the Research repo) | 53 KB | Adds partitions and vertex shuffling ("looking at the entire recoloring digraph"), independent transversals ("a more powerful tool"), vertex-transitive graphs, edge colouring, and a "potential potential tool" chapter | The recolouring-digraph and potential-method sketches bear on the K8 lock (M3) and the density endgame (M6) |

### Landon Rabern's code, data and unpublished notes

Rabern's public GitHub ([github.com/landon](https://github.com/landon)) is mirrored as git bundles in `~/bk_run/landon_archive` (restore with `git clone Research.bundle Research`). As of Dec 8 the mirror is complete: all 13 repos on his profile are bundled, with checksums in SHA256SUMS. The published papers are listed in §11.

| Repo or folder | Contents | Use here |
| --- | --- | --- |
| `Research/bk/bk.tex`, notes on BK (2017) | "Permissible collections" of graphs; a counterexample has a vertex in no clique on ⅔Δ + 2 vertices; K_{Δ−3} for Δ ≥ 13; BK for vertex-transitive graphs with Δ ≥ 13 | Framework for proving BK inside hereditary classes; background for the symmetric counterexample hunt |
| `Research/bk/bk-survey.tex`, survey draft (2017) | In a minimum counterexample with Δ ≥ 8, every vertex outside a K_{Δ−1} has at most one neighbour in it. If every vertex lies in a clique on ⅔Δ + 2 vertices (8 when Δ = 9), the graph contains K_Δ. A dense-neighbourhood version | Directly relevant to the ω = 8 rung (M3). Check whether Theorem H already uses these |
| `Research/bk/monster.tex`, "Taming the Borodin–Kostochka monster" (2017) | A smallest counterexample M at Δ = 9 has at least 71 vertices, 3 ≤ α(M) ≤ 2\|M\|/9, a complete low-vertex subgraph on at most 7 vertices, and a complement whose connectivity equals its minimum degree. Statements only. The dissertation proves some of them: the low-vertex clique (Lemma 7.2.20), at most 7 low vertices (Lemma 7.2.21), and α ≥ 3 (Beutelspacher–Hering, via Thm 8.7.2). The 71-vertex bound and the complement-connectivity claim still need proofs | Constraints for any counterexample search. Unverified: find or reconstruct the proofs |
| `Research/bk/lemma1.tex` (2020) | Homogeneous cliques (sets of twins) in a vertex-critical counterexample have at most 3 vertices. The proof cites Lemmas 4.49 and 4.29 of the long arXiv v1 of the mules paper | Relevant to the twin-free core (M6) |
| [arXiv 1203.5380v1](https://arxiv.org/abs/1203.5380v1), the long first version of the mules paper | Many more lemmas than the published version, including Lemmas 4.29 and 4.49 | Source of reducible configurations; read before re-deriving anything about mules |
| `Research/thesis/mules.tex` and `Research/mules/mules.tex` | Thesis chapters on mules: the K3 ∨ E6 conjecture (equivalent to D8-type statements), joins A1 ∨ A2, history of the bounds | Background, with statements in their original form |
| `Research/BKRecolor/BKrecolor.tex` (2014) | When K4 ∨ B is not d1-choosable; a partition lemma for large Δ; a sketch that χ ≥ Δ ≥ 50 forces K_Δ | A recolouring strategy not pursued here; possibly useful for the Hall-extension toolkit |
| `Research/fractional BK/` (2014) | A fractional analogue: χ_f ≤ 4 − 2/81 in a related setting | A relaxation to test ideas on |
| `Research/choiceBKlarge/` | Notes and drafts of the list version of BK for large Δ (2012 drafts) | Background for the stronger-induction idea |
| `Research/Graph Data/Borodin Kostochka/` | "winners" files: the d1-choosable and AT graph lists | Origin of the d1 catalogue |
| `Research/` other folders | `DeltaCritical`, `conjectures`, `partition note`, `destroying`, `DenseNeighborhoods`, `ImprovedEdgeBound`, `4ListCriticalEdgeBound`, `hall`, `Tarpits` | Sources of the published papers; the edge-bound folders matter for the density endgame |
| WebGraphs (C#) | Choosability library; `Console/FindChoosables.cs` generated the graphdata sets | The engine Konigsberg plans to re-implement; reference oracle for d1-choosability checks |
| [landon.github.io](https://landon.github.io/) | Site, including [graphdata](https://landon.github.io/graphdata/) (BK data sets), Playground and SageGraphUI | Public data sets and his CV |

**Also in the mirror (added Dec 8).** `Playground` ("storage of ideas in progress", JavaScript), `SageGraphUI` (a WebGraphs interface over Sage's graph functions) and `Logic` are worth a look. The others (`MachineLearning`, `lucid`, `Tanks`, `InterviewStudy` and two forks) are unrelated to BK.

**His paper index.** The old Google Sites math page now redirects to a sign-in and is gone. `math.html` in the landon.github.io repo replaces it: a full publication list with links. The PDFs sit in `graphdata/Papers/`. Ones not available elsewhere:

| File | What it is |
| --- | --- |
| `catlin dissertation.pdf` | Catlin's 1976 PhD thesis, the source of the reduction of BK to Δ = 9 |
| `girth_kostochka.pdf` | A Kostochka paper (18 pages, scanned without a text layer) |
| `bkequiv.pdf` | The 45-page long version of the mules paper (Aug 2012) |
| `bk.pdf` | The 2017 BK notes, compiled |
| `main_fancy.pdf`, `prospectus.pdf` | His thesis and its 2012 prospectus |
| `borodin-kostochka.pdf` | The original 1977 paper |

**His thesis.** "Coloring graphs from almost maximum degree sized palettes" (ASU, 2013), on [ASU's repository](https://keep.lib.asu.edu/system/files/c7/81515/Rabern_asu_0010E_12641.pdf). Chapter 7 (mules) is load-bearing for this project:

- Thm 7.2.23: no K8 in a 9-mule with α ≤ 6.
- Lemma 7.2.10: a vertex outside a K8 sees at most one vertex of it.
- Lemma 7.2.17: no K3 ∨ E6 in a 9-mule.
- Lemma 7.2.20: the low vertices form a clique.
- Conj. 7.0.15: every 9-mule contains a K8.
- Conj. 8.5.2.

#### Map of the dissertation

The full text (93 pages) is archived at `~/bk_run/landon_archive/thesis/main_fancy.pdf`, with the 2012 prospectus beside it. ASU's server refused the download, but the GitHub copy is complete. Numbering below is the dissertation's own.

| Ch. | Content | Results this project uses or should use |
| --- | --- | --- |
| 3 | Catlin's vertex shuffle; partitioning theorems; destroying incomplete components | The partition theorem behind step 1 of the K6 reduction (also in the 2013 Discrete Math paper) |
| 4 | Reducing Δ; hitting all maximum cliques | Lemma 4.2.2: for a hereditary property, BK reduces to Δ = 9 (Kostochka's reduction). Lemma 4.2.1: passing from C_{k,j} to C_{k−1,j} (used in Theorem C). King's Lemma 4.1.5: an independent set hits every maximum clique when ω > ⅔(Δ + 1) |
| 5 | d1-choosability of joins A ∗ B (with Cranston) | Complete classification of which joins are not d1-choosable (Lemmas 5.3.18–5.3.46), the theory behind the d1 catalogue. Lemma 5.3.27: K3 ∗ P4 is d1-choosable, the contradiction in step 3 of K6. Lemma 5.4.2: a minimum counterexample has connectivity equal to its minimum degree |
| 6 | Claw-free graphs | BK for line graphs (6.1.7), quasi-line graphs (6.3.5) and claw-free graphs (6.4.5) |
| 7 | Mules (with Cranston) | Lemma 7.0.7: a vertex outside a K8 sees at most one of its vertices. Lemmas 7.2.15 and 7.2.16: colourings that separate or join chosen pairs. Lemma 7.2.17: K3 ∗ E6 occurs only in M7,1, M7,2 and M8. Lemma 7.2.18: the restriction on joins A ∗ B. Lemma 7.2.20: low vertices form a clique. Lemma 7.2.21: at most k − 2 low vertices (7 at k = 9). Theorem 7.2.23: no K_{k−1} in a (k, a)-mule with a ≤ k − 3 (Theorem H sharpens this). Equivalent conjectures 7.0.8–7.0.15, including 7.0.14, a version for Δ ≥ 5 with K_{t,k−t} excluded for 2 ≤ t ≤ k − 2 |
| 8 | Strong colouring and the recolouring technique | Cor 8.4.2: if every vertex lies in a clique on ⅔Δ + 2 vertices, the graph contains KΔ. Thm 8.5.1: BK reduces to irregular critical graphs with χ = Δ = 8. **Conj. 8.5.2: every critical graph with χ ≥ Δ = 8 is regular**, which implies BK. Thm 8.6.4 (dense neighbourhoods). Thm 8.7.2: χ ≤ max{ω, Δ − 1, 4α}, so BK at Δ = 9 when α ≤ 2. Thm 8.7.3: BK when Δ is of order √n |
| 9 | List BK for large Δ | Thm 9.1.1, the basis of the later Choi–Kierstead–Rabern paper; Lemmas 9.3.1 and 9.5.x analyse how vertices outside a K_{Δ−1} attach to it |

**Two connections the plan should use.**

- **Theorem 8.5.1 with Conj. 8.5.2 is the balanced-core route in Rabern's own terms.** The project's core (8-regular, or exactly one degree-7 and one degree-9 vertex) is what remains after his reduction. Any M6 work should start from his statement, not ours.
- **Thm 8.7.2 settles BK at Δ = 9 only for α ≤ 2.** Theorem C would extend this to α ≤ 3, a real improvement on the dissertation, provided its computations pass the audit.

### Earlier results missing from the summary

The Oct–Nov sessions recorded these in bkdb's `claims.json`, but the summary in §1 never listed them. Audit each before relying on it.

| Result | Claim id | Status | Depends on |
| --- | --- | --- | --- |
| **Theorem C:** BK holds for every graph with α ≤ 3 | `bk-alpha-le-3` | argued + computed | Rabern Thm 7.2.23, Lemma 4.2.1 and Lemma 7.2.17; the D8*(ω ≤ 6, α ≤ 3) computations |
| BK for α ≤ 4, needing only D8*(ω ≤ 6, α = 4) at n = 25–27 | `d8-alpha4-partial` | partial; the n = 25–27 searches were running on the iMac | as Theorem C |
| **Theorem H:** no K8 in a 9-mule with α ≤ 7 | `thmH-mule-no-Kk-1` | argued | Sharpens Rabern's Thm 7.2.23 (α ≤ 6) with an independence count when Hall fails on the K8. Uses Lemma 7.2.10 (= Cranston–Rabern Cor 2.11) |
| A K8 in a 9-mule has at most one degree-8 vertex | `k8-at-most-one-low` | argued | Lemma 7.2.10 and minimality of the mule |
| At α = 7, a K8 forces a "locked" pair of maximum colour classes | `a7-mule-k8-locked` | argued | superseded by Theorem H at α = 7; the same lock blocks the Δ = 8 ladder and α = 8 |

**Resolved question.** Theorem H already uses the fact that a vertex outside a K8 sees at most one of its vertices (Lemma 7.2.10). The 2017 survey draft states the same fact, so it adds nothing new for M3. The genuinely new inputs for M3 are Rabern's statement that if every vertex lies in a K8 the graph contains K9, and the "monster" facts (statements only, so they need proofs).

**First task addition.** Before step 2, read `bk/bk-survey.tex`, `bk/monster.tex` and arXiv 1203.5380v1. Add each usable statement to `claims.json` as "cited (Rabern, unpublished)" until its proof is checked.

### Untried ideas

None of these has been tested. Each has a cheap first test listed, so it can be dropped quickly if it fails.

| Idea | Why it might work | Cheap first test |
| --- | --- | --- |
| Path-club rotation | Swapping the entering vertex with a path vertex may give another minimum partition in which the path is shorter or the move closes a triangle. That removes path clubs, and the triangle case is done. | Encode the rotation as an allowed move in `eng.py` and rerun the v5 survivors |
| Cycle Pairing Lemma | If X's three unmoved members all see the same four consecutive club vertices, that is an induced K3 ∨ P4, which is impossible (CR Lemma 3.10) | Check the statement on every stored path-club SAT witness |
| Path clubs as chains of K2 clubs | A club path on 2k vertices splits into k edges, and the proved K2-club machinery might apply edge by edge | Test whether the K2-club feeder split covers each edge's entries |
| Symmetric counterexample hunt | If BK fails, or the core is non-empty, small symmetric examples are the likeliest place to find it | SAT-check χ and ω for circulant and Cayley graphs of degree 9 (mules) and degree 8 (core) up to about 40 vertices; first check the literature for prior searches |
| Stronger induction hypothesis | Rabern conjectured that BK holds for list and online-list colouring. Stronger statements sometimes make induction go through, as in Thomassen's proof of 5-choosability of planar graphs. The DP version is now known for very large Δ (Dvořák–Mikšaník) | Check that the K6 reduction steps still hold for list colouring |
| Deterministic Hall extension | Chen's Δ ≥ 750 proof extends colourings over cliques by finding repeated colours, then applying Hall's theorem. A deterministic version, with Kempe chains supplying the repeats, fits the ω = 8 and ω = 7 rungs | Model Q plus its outside neighbours plus Kempe swaps in SAT for ω = 8 |
| Automated discharging | Linear programming can search for charge rules once the reducible configurations are listed | Run an LP over the d1 catalogue configurations on the core census graphs |
| Early Lean formalisation | Formalising the finite club-local lemma forces exact statements and catches indexing errors, the failure mode earlier sessions worried about most | State Lemma 4 and Lemma 5(a) for an (r1, r2, r3)-partition in Lean |

### First tasks for the next model

Do these in order. Each ends with an updated `claims.json` and a dated status line added to the end of this section.

1. **Consolidate.** Put everything under Assets into one repository: the bkdb repo plus `bk_run/pathclub`, the catalogue, `bk_clublocal.tgz` and `BK_K6_handoff.md`. Reconcile the two copies of `claims.json`.
2. **Audit the foundations.** Find or rewrite the derivations of four carried-over claims, and give each a ledger status:
    - BK ⇐ D8* and BK ⇐ D8*irr;
    - an empty balanced core implies BK;
    - Theorem H (no K8 in a 9-mule when α ≤ 7);
    - "D8* verified for ω ≤ 6 with n ≤ 24".
    Earlier sessions could not vouch for some of these. Read chapters 4–6 of Stiebitz, Schweser and Toft, Brooks' Theorem (Springer, 2024) and Rabern's dissertation chapters 7–8 first, since the standard proofs may already be there. Anything that fails the audit comes off the ladder.
3. **Certify what exists (M0, M1).** Re-encode the α = 3 search and the 17,376 club-local instances as CNF from scratch, without reusing the old encoders. Solve them with kissat and check the proofs with drat-trim. Disagreements with the old results are the most valuable possible output of this step.
4. **Path clubs (M2), four weeks at most.** Run the cheap tests for rotation, the Cycle Pairing Lemma and K2 chains (Untried ideas). Pursue whichever survives with a hand proof, applying the must-fail test at Δ = 7 and Δ = 8. If nothing closes in four weeks, write up M2a.
5. **Write K6** (M2, or M2a) at success levels 1 and 2. Send it to Dan Cranston before posting it.
6. **Climb.** Start the ω = 8 rung (M3) with the deterministic Hall-extension toolkit. In parallel, start the core census for M6.

**Standing instruction.** Report negative results as plainly as positive ones. A clean "this route is dead, and here is why" has been the project's most reliable form of progress.

## 1. Summary

The main live result is K6 at χ = Δ = 9, improving the 1977 K5 bound. It is reduced to one substantive gap (path clubs) plus verification. Full BK is not within reach: every route ends at the same balanced 8-chromatic core.

Status words: **proved** = written proof read at least once; **argued** = hand argument not yet independently checked; **computed** = machine result, one implementation unless noted; **open** = not done.

| Result | Status |
| --- | --- |
| χ = Δ = 9 ⇒ K6, conditional on Lemma 9′ | argued |
| Lemma 9′ for K2 clubs, triangle-only scope | argued + computed (17,376 instances UNSAT, one encoder) |
| Lemma 9′ for path clubs | open |
| Only 7-mules with α ≤ 3 are M7,1 and M7,2 | computed; independent re-check done to n = 15, running for n = 16–24 |
| D7 ⇒ M7,1, M7,2 are the only 7-mules (descent route is a dead end) | proved (short, from Cranston–Rabern Lemma 2.16) |
| D8* ⇒ M8 is the only 8-mule (D8* route is stronger than BK) | argued (same argument) |
| Full BK at Δ = 9 | open; no viable route |

Earlier results not in this table, each to be audited: BK for α ≤ 3 (Theorem C); BK for α ≤ 4 apart from n = 25–27; no K8 in a 9-mule with α ≤ 7 (Theorem H); a K8 in a 9-mule has at most one degree-8 vertex. Details are in §0.

## 2. The K6 programme

**Why it is new.** At Δ = 9 the best known is K5 (Borodin–Kostochka 1977; Galindo–McDonald 2024). Mozhan's ⌊(2Δ+1)/3⌋ needs Δ ≥ 10, and Cranston–Rabern's K_{Δ−3} needs Δ ≥ 13. Δ = 9 is the one value where the partition sizes must be (3,3,2), and a bipartite part breaks their club argument.

**The reduction.** G is 9-critical with Δ = 9 and ω ≤ 5. Take a minimum (3,3,2)-partition and run Cranston–Rabern move sequences.

1. Rabern's partition theorem, outcome (1), always gives K6 (argued).
2. Under ω ≤ 5, joinedness never blocks a move (argued).
3. Terminal analysis: if the final active component has an unmoved vertex, G has a K6 or an induced K3 ∨ P4, which is impossible (argued).
4. So K6 follows from Lemma 9′: no club is ever exhausted (all of its vertices already moved).

**Lemma 9′, by club type.**

| Club | Status |
| --- | --- |
| 3-part club activated 4 times | Cranston–Rabern Lemma 9, with transferred Lemma 6 for a K2 partner; line-by-line rewrite pending |
| K2 club of P3 entered 3 times | argued + computed, assuming every P3 active component is a triangle (other thread's write-up) |
| Path club of P3 (long odd cycle) | open; the one substantive gap. The bounded search leaves survivors under three rule variants (§8) |

**Key ingredients of the K2 case (other thread).**

- Lemma 4 and Lemma 5(a) hold for the bipartite part with Cranston–Rabern's own proofs.
- A move strategy (prefer moves between the 3-parts; never exhaust if avoidable) gives the Pairing Lemma: every unmoved vertex of a K4 sending into P3 has split (3,4,2). Its two P3-neighbours lie on opposite sides of one component.
- Ping-pong with original members gives K6 directly.
- Lemma 6 transfers to clubs in P3, with new short proofs. Lemma 7 does **not** transfer when the P3 club is active, and the final computation does not use it.
- Club-local reduction: any exhaustion is witnessed by the history of the 2-vertex club plus at most two 3-part clubs. With feeders this gives 17,376 finite instances, all UNSAT.

**What still separates this from a theorem.**

1. Path clubs.
2. A second reading of the Lemma 6(b) transfer with a K2 club, and the Lemma 9 rewrite.
3. An independent implementation of the club-local search.
4. Independent checks of the argued reduction steps 1–3 and the pigeonhole step.
5. One assembled write-up.

## 3. 7-mules with small independence number

**Theorem (computed).** The only 7-mules with independence number ≤ 3 are M7,1 and M7,2.

- **α ≤ 2:** every candidate complement was generated with nauty and checked by SAT. The only graph is C13 = M7,2.
- **α = 3:** a search over n = 13–24 (Turán gives n ≤ 24) found no graph without K3 ∨ E5. Cranston–Rabern Lemma 2.16 then leaves only M7,1 and M7,2.
- **Independent re-check:** a separately written search (different solver, its own pattern enumeration) matches through n = 15. It is running on the iMac for n = 16–24.

**Extension to α = 4.** Turán and Andrásfai–Erdős–Sós give n ≤ 29. For n ≥ 25, χ ≥ 7 is automatic. n = 29 has 16 of 21 patterns cleared, and n = 25–28 are queued. n = 14–24 is out of reach by brute force (about 1,000–10,000 patterns per n, each over 150 s).

This is a short-paper result once the re-check finishes.

## 4. Routes to full BK

No route reaches BK. After K6, BK still needs ω ∈ {6, 7, 8} ruled out for 9-mules, and every route below stalls on that.

| Route | What it needs | Why it stalls |
| --- | --- | --- |
| Clique ladder (K6 → K7 → K8 → K9) | each rung separately | The partition method guarantees only 9 − max r_i, i.e. K6. A guaranteed K7 needs all-bipartite parts (2,2,2,2), where the club lemma fails even in the Δ = 7 analogue (M7,2 simulation). |
| No K8 in 9-mules | Theorem H covers α ≤ 7 | The general case is the "K8 lock", a slack-1 Kempe core. |
| D8* / D8*irr (BK ⇐ D8*) | every critical χ = Δ = 8 graph with ω ≤ 7 contains K3 ∨ E6 | Implies M8 is the only 8-mule, an open classification stronger than BK. Verified only for α ≤ 3, for ω ≤ 6 with n ≤ 24, and for α = 4 down to n = 27. |
| Descent (BK ⇐ D7 + Lift_B) | D7 | D7 implies M7,1 and M7,2 are the only 7-mules: a Δ = 7 classification with known counterexamples nearby. Abandoned. |
| Hitting sets / R2 sets | independent sets meeting every K5 or K4 | Covers only ω ≤ 6 on cores of ≤ 14 vertices; superseded by K6. |
| Reed-type probabilistic arguments | large Δ | Best explicit bound is Δ ≥ 750 (Chen 2026); nothing transfers to Δ = 9. |

**The common core.** Every route ends at the same object: twin-free, K8-free critical graphs with χ = 8 that are 8-regular, or have exactly one degree-7 and one degree-9 vertex. Local, Kempe, potential and partition arguments all stall there. BK needs a new global idea for this core.

## 5. Most promising routes to BK

Ranked by how much each turns current work into progress. None reaches BK without a new idea.

1. **Clique ladder from K6, next rung ω = 8.** Finish K6, then rule out K8 in 9-mules. Theorem H already covers α ≤ 7, and the K8 lock is one well-defined structure (a K8 plus its neighbours). If it closes, BK at Δ = 9 is down to ω ∈ {6, 7}. Odds for the ω = 8 rung: roughly 20–30%.
2. **The balanced core.** Every route reduces to twin-free, K8-free critical graphs with χ = 8 that are 8-regular, or have one degree-7 and one degree-9 vertex. It is the single object BK turns on, and the place where outside expertise matters most. Candidate approaches: a global counting or potential argument, Kempe-chain connectivity on the whole graph, or a computer census of small cases to find structure. No current method works.
3. **Pushing the partition method past K6.** A guaranteed K7 needs all-bipartite parts, where the club lemma fails even in the Δ = 7 analogue. This needs a replacement for the club argument. Low odds.

### Proof dependency graph

_[embedded chart/diagram: see the Claude Doc]_

Arrows point from a result to what it implies. K6 rests on the three reduction steps and Lemma 9′. Lemma 9′ rests on the three club types, of which only path clubs are open. Both the ω = 8 rung and the D8* route funnel into the same balanced core.

## 6. Computations

| Computation | Result | Meaning |
| --- | --- | --- |
| D7 search, α = 3, n = 13–24 | all UNSAT | basis of the 7-mule theorem |
| α ≤ 2 exhaustive (nauty + SAT) | only C13 | closes α ≤ 2 independently |
| Independent re-check, α = 3 | matches n = 13–15; n = 16–24 running (iMac) | independent confirmation |
| α = 4, n = 29 → 25 | n = 29 at 16/21; rest running (iMac) | extends the 7-mule theorem |
| Lemma B, α = 3 | n = 15 and n = 21–30 UNSAT; n = 20 at 219/376 (stopped); n = 16 partial (stopped) | feeds the abandoned descent route |
| Static re-entry test (14 vertices) | survivor with forced edges only | local reducibility cannot settle re-entry |
| Move-sequence simulation on known critical graphs | exhaustion only with all-bipartite parts (M7,2, r = (2,2,2)) | evidence that Lemma 9′ holds when senders are K4s |
| Club-local search (other thread) | 17,376 instances UNSAT | K2-club case of Lemma 9′ within triangle scope |

One encoder each, except the α = 3 search, which has two implementations.

## 7. Next steps

1. **Path clubs:** extend Lemma 9′ to odd cycles of length ≥ 5 in P3, as the exhausted club, as destinations and as feeders. This is the only substantive gap for K6.
2. **Verification:** a second reading of the Lemma 6(b) transfer and the Lemma 9 rewrite, an independent implementation of the club-local search, and independent checks of the argued reduction steps.
3. **Write-up:** assemble K6 at Δ = 9 as one argument, then send it to Dan Cranston with the transfers flagged.
4. **Bank the 7-mule theorem:** finish the iMac re-check (n = 16–24) and write the short paper.
5. **BK itself:** treat the balanced 8-regular core as the real problem. Of the next clique rungs, ruling out K8 (ω = 8) is the best-defined.

## 8. Update, Dec 8: literature and path clubs

**Literature.** Nothing on arXiv improves the K5 bound at Δ = 9, so K6 would still be new. Recent work is either large-Δ or about H-free classes:

| Paper | Result | Bearing on this work |
| --- | --- | --- |
| [Chen, arXiv 2611.05423](https://arxiv.org/abs/2611.05423) (v3, Nov 24) | BK for Δ ≥ 750 | Probabilistic, with computer-checked bounds; no route down to 9 |
| [Fiujlaali, arXiv 2610.40279](https://arxiv.org/abs/2610.40279) (Oct 29) | BK for (diamond, L4)-free and (diamond, K5+)-free graphs | Class result; maximum-clique structure in diamond-free critical graphs |
| Fiujlaali, A clique-extension theorem for BK, [DMGT 2026](https://doi.org/10.7151/dmgt.2660) | BK for (diamond, Ft)-free graphs, Δ ≥ 2t + 1 | Class result, not a general clique bound |
| [Liu, Sun, Wang, Zeng, arXiv 2603.16670](https://arxiv.org/abs/2603.16670) | BK for Δ ≥ 5.3 × 10^6 | Superseded by Chen |
| [Dvořák, Mikšaník, arXiv 2603.14427](https://arxiv.org/abs/2603.14427) | DP-colouring version for Δ ≥ 3 × 10^9 | None at Δ = 9 |
| [arXiv 2607.12367](https://arxiv.org/abs/2607.12367) | BK for (P6, C4)-free graphs | Class result |

**Path-club search (Nov 10–11, plus a v7 run on Dec 8).** The search (`bk_run/pathclub`) uses its own CP-SAT engine. It shares only the catalogue matcher with `window.py`. It did not close the gap.

| Run | What it adds | Result |
| --- | --- | --- |
| first pass (`all.txt`) | base model, 285 instances | 37 SAT |
| refined, v2, v3 | T feeders split; club-path integrity; Lemma 4(2) for every active vertex | survivors at every stage (v3: 24 SAT, 8 timeouts) |
| v4, v5 | K feeders split; full engine | v5: 59 SAT, 1 timeout, 13 UNSAT |
| v6 | v5 survivors, plus x not attached to the club at e1 | 4 SAT, 8 timeouts |
| v7 (Dec 8, 150 s limit, partial) | relaxed move rule; cycle stuck only if all its exits are dead | first 5: 3 SAT, 2 timeouts |
| x4 | stuck K4 in a 3-part club under the relaxed rule | 12 of 18 SAT |

- **Survivors occur at the shortest path club.** The v5 witness `v5sat_19` uses a 4-vertex path that closes to a C5, so the problem is not an artefact of the uniform-in-k abstraction. The escapes use unnamed vertices moving into and out of P3 during gaps.
- **The relaxed rule is not a free fix.** It reopens a stuck-K4 case in the 3-part clubs (x4).
- **Status.** SAT is only a candidate: nothing shows these local histories extend to a 9-critical graph. Lemma 9′ for path clubs stays **open**, and more local refinement has stopped paying off.

## 9. Plan, part A: finish K6

Target theorem: every graph with χ = Δ = 9 contains K6. Budget: about 8 weeks, with a hard gate at week 4. Meanwhile bank the 7-mule paper (iMac re-check, then write-up), which does not depend on any of this.

1. **Freeze the skeleton (week 1).** Write the full argument once, end to end, as a list of numbered lemmas: Step 1 (Rabern's partition theorem, outcome 1), Step 2 (joinedness never blocks), Step 3 (terminal analysis), the pigeonhole step, and Lemma 9′ for each club type. Give each lemma a claims.json status. This pins down exactly what path clubs must supply, and nothing else.
2. **Path clubs (weeks 1–4).** Three attacks, cheapest decisive one first:
    1. *Avoid them.* Find a tie-break among minimum (3,3,2)-partitions under which a long odd cycle never becomes active. The candidate move is rotation: when x must enter P3 at the two ends of an even path, swap x with a path vertex to get another minimum partition in which the path is shorter or the move closes a triangle. If that works, the proved triangle case finishes K6. Test each candidate tie-break in the engine before attempting a proof.
    2. *Kill them with K3 ∨ P4.* Entrants alternate between P1 and P2 (the Alternation Lemma), and p1 and x come from the same club X. Target a **Cycle Pairing Lemma**: X's three unmoved members all see the same four consecutive club vertices. That is an induced K3 ∨ P4, which is impossible by Cranston–Rabern Lemma 3.10, the same contradiction Step 3 already uses. Check the statement against the v5 witnesses first. If a witness violates it, the lemma is false as stated.
    3. *Ground truth.* Simulate move sequences on real critical graphs in the Δ = 7 and Δ = 8 analogues. If a long odd cycle is exhausted there, the current move strategy cannot work and attacks 1 and 2 must change it.
    - Gate at week 4: closed, continue to step 3. Not closed: write up K6 conditional on every P3 active component being a triangle, send it to Cranston with the gap stated, and start part B.
3. **Machine-checkable verification (weeks 4–6).** Re-encode the club-local and feeder instances as plain CNF, solve them with kissat, and check DRAT proofs with drat-trim. Then the 17,376 UNSAT verdicts no longer rest on trusting CP-SAT or one encoder. Add a witness checker for the SAT controls.
4. **Human verification (weeks 4–8).** Get second readings of the Lemma 6(b) transfer with a K2 club, the Lemma 9 rewrite with a K2 partner, and steps 1–3. Ideally ask Cranston or a student of his. Optionally formalise the finite case split in Lean (Konigsberg).
5. **Write-up (week 8).** Title: "Graphs with χ = Δ = 9 contain K6". Send it to Cranston before posting to arXiv.

## 10. Plan, part B: from K6 to BK

There is no known route from K6 to BK. This part is a ladder of separately publishable results, ending at the one step that needs a new idea. After K6, a counterexample is a 9-mule G with a maximum clique Q of order ω ∈ {6, 7, 8}. A degree-9 vertex of Q has 10 − ω neighbours outside Q: 2 when ω = 8, 3 when ω = 7, 4 when ω = 6. The larger the clique, the more constrained it is, so the ladder runs from ω = 8 down.

1. **Build the clique-extension toolkit first (1–2 months).** Colour G − Q with 8 colours, which is possible by criticality. Each q ∈ Q then keeps a list of at least ω − 2 free colours, and Q extends exactly when these lists have a system of distinct representatives (Hall). A counterexample is one where Hall fails for every 8-colouring of G − Q. The tools for forcing Hall to hold:
    - Kempe recolouring outside Q to create repeated colours on N(q) − Q, which enlarges lists. This is a deterministic version of Chen's Δ ≥ 750 mechanism (repeated colours, then Hall).
    - Rabern's d1-choosable catalogue, which excludes local configurations around Q.
    - Gallai's theorem: degree-8 vertices induce a Gallai forest.
    Deliverable: a lemma library, with each item checked by SAT on the finite neighbourhood of Q.
2. **Rung ω = 8, no 9-mule contains K8 (the K8 lock).** Theorem H already covers α ≤ 7. Each vertex of Q has only 2 outside neighbours, so Q's neighbourhood has at most 16 outside edges. That makes it a finite object the toolkit can search exhaustively, modulo Kempe chains leaving the neighbourhood. Those chains are the slack-1 core, and handling them is the real work. Payoff: "χ = Δ = 9 ⇒ K6, and no 9-mule has ω = 8". Odds 20–30%.
3. **Rung ω = 7.** The same toolkit with 3 outside neighbours per clique vertex. It is harder, and it is only worth starting once ω = 8 is closed and shows which Kempe arguments carry over.
4. **Rung ω = 6.** The hardest, because K6 is exactly what part A delivers and no more. Two options: push the partition machinery using the K6 it produces as extra structure, or treat ω = 6 directly with the toolkit.
5. **The endgame: the balanced core.** Every rung and the D8* reduction end at twin-free, K8-free, 8-critical graphs that are 8-regular or have exactly one degree-7 and one degree-9 vertex. These have average degree exactly 8, while Kostochka–Yancey guarantees only 54/7 ≈ 7.71 for 8-critical graphs. The Rabern-style attack:
    1. **Census.** Generate small candidates via their complements ((n − 9)-regular for the regular case) and check χ with SAT, to find members or near misses.
    2. **Reducibility.** Determine which d1-catalogue configurations, and which configurations reducible by the K6 and K8 results, cannot occur in a core graph.
    3. **Discharging.** Search for charge rules by linear programming, in the computer-assisted discharging style, that use those reducible configurations to prove average degree above 8. An empty core would prove BK through the D8*irr reduction, which needs re-checking.
    4. **Potential method.** In parallel, look for a Kostochka–Yancey-type potential function strengthened by the twin-free and K8-free hypotheses.
    Cranston and Rabern have used discharging for edge bounds on list-critical graphs, so this is the natural continuation of Rabern's work. The gap from 7.71 to 8 is large, and closing it needs a new idea. Odds: low.

**What K6 contributes to BK.** Directly, very little: it removes ω ≤ 5 and supplies a large clique for the toolkit in step 1. Its real value is a verified new theorem, plus a test of the partition and club machinery that later rungs reuse.

## 11. Rabern's papers relevant to this work

From his [CV](https://landon.github.io/graphdata/Things/rabern%20cv.pdf). C = Cranston, K = Kierstead, Ko = Kostochka, S = Stiebitz.

| Paper | Venue | Role here |
| --- | --- | --- |
| Graphs with χ = Δ have big cliques (C), [arXiv 1305.3526](https://arxiv.org/abs/1305.3526) | SIAM J. Discrete Math. 29 (2015) | Mozhan partitions, clubs, Lemmas 4–9: the machinery of the K6 programme |
| Conjectures equivalent to the Borodin–Kostochka conjecture that appear weaker (C), [arXiv 1203.5380](https://arxiv.org/abs/1203.5380) | European J. Combin. 44 (2015) | Mules, M7,1, M7,2, M8; Lemma 2.16 (the D7 and D8* traps); d1-choosability lemmas 3.3–3.10 |
| Partitioning and coloring graphs with degree constraints, [arXiv 1202.5855](https://arxiv.org/abs/1202.5855) | Discrete Math. 313 (2013) | Partition Theorems 2.1 and 2.2 (Step 1 of K6); allows r_i = 2 |
| Brooks' Theorem and Beyond (C), [arXiv 1403.0479](https://arxiv.org/abs/1403.0479) | J. Graph Theory 80 (2015) | Survey of Brooks-type results and BK background |
| Graphs with chromatic number close to maximum degree (Ko, S) | Discrete Math. 312 (2012) | Cliques among high-degree vertices; small-Δ examples |
| Δ-Critical graphs with small high vertex cliques | J. Combin. Theory Ser. B 102 (2012) | High-vertex-clique bounds for Δ-critical graphs |
| Destroying non-complete regular components in graph partitions | J. Graph Theory 72 (2013) | Partition technique behind the regular-component outcomes |
| Coloring graphs with dense neighborhoods | J. Graph Theory 76 (2014) | Colouring when neighbourhoods are dense; relevant to the balanced core |
| On hitting all maximum cliques with an independent set | J. Graph Theory 66 (2011) | Basis of the hitting-set and R2 routes |
| The Borodin–Kostochka conjecture for graphs containing a doubly critical edge | Electron. J. Combin. 14 (2007) | BK for a structural special case |
| A strengthening of Brooks' Theorem for line graphs | Electron. J. Combin. 18 (2011) | BK-type bound for line graphs |
| Coloring claw-free graphs with Δ − 1 colors (C) | SIAM J. Discrete Math. 27 (2013) | BK for claw-free graphs; d1-choosability methods |
| List-coloring claw-free graphs with Δ − 1 colors (C) | SIAM J. Discrete Math. | List version of the above |
| A note on Reed's conjecture | SIAM J. Discrete Math. 22 (2008) | ω, Δ, χ bounds related to BK |
| Beyond Degree Choosability (C) | preprint | Generalises d1-choosability; the reducibility catalogue builds on this line |
| Extracting list colorings from large independent sets (K) | J. Graph Theory | Independent-set colouring techniques |

**Further papers not in the table above.** The CV dates from about 2016, so later papers are missing from it. Several of these matter for the density endgame and the Hall-extension toolkit.

| Paper | Venue | Role here |
| --- | --- | --- |
| Edge lower bounds for list critical graphs, via discharging (C) | Combinatorica | Discharging template for the core density attack (M6) |
| Improved lower bounds on the number of edges in list critical and online list critical graphs (K) | J. Combin. Theory Ser. B | Density bounds; potential-method background for M6 |
| A better lower bound on average degree of 4-list-critical graphs | Electron. J. Combin. 23(3) (2016) | Density method |
| A better lower bound on average degree of k-list-critical graphs | [arXiv 1602.08532](https://arxiv.org/abs/1602.08532) | Its open bad-K2 problem is Brian's separate "Rabern's problem" note |
| A note on coloring vertex-transitive graphs (C) | Electron. J. Combin. 22(2) (2015) | Rabern's notes record BK for vertex-transitive graphs with Δ ≥ 13, so a symmetric counterexample at Δ = 9 is not ruled out |
| A game generalizing Hall's theorem | Discrete Math. 320 (2014) | Hall-type tool for the clique-extension step |
| Coloring (P5, gem)-free graphs with Δ − 1 colors (C, H. Lafayette) | J. Graph Theory 101 (2022) | BK for a graph class |
| The list version of BK for graphs with large maximum degree (Choi, Kierstead, Rabern) | 2023 | List BK for large Δ; background for the stronger-induction idea |
| Conjectures equivalent to BK that appear weaker, long version ([arXiv 1203.5380v1](https://arxiv.org/abs/1203.5380v1)) | arXiv v1 | Many more mule lemmas than the published version |

**Canonical bibliography.** [brianrabern.net/#/landon/research](https://brianrabern.net/#/landon/research) lists all 52 of Rabern's works with links, plus a BibTeX file ([landon-pubs.txt](https://brianrabern.net/landon-pubs.txt)). Use it in place of the CV. Three entries there have broken links: their DOIs are written as relative paths, so they resolve to brianrabern.net/10.…. They are *Beyond Degree Choosability*, *List-Coloring Claw-Free Graphs with Δ−1 Colors* and *Short fans and the 5/6 bound for line graphs*.

**Special issue in his honour.** *Discrete Mathematics* 346(11), 2023, edited by Brian Rabern, Dan Cranston and Hal Kierstead. Two papers in it matter here:

| Paper | Role here |
| --- | --- |
| Haxell, MacDonald, *Large cliques in graphs with high chromatic number* | χ = Δ − 1 and Δ ≥ 66 imply K_{Δ−17}, by a proof that closely parallels Cranston–Rabern's big-cliques argument. A second worked instance of the partition and club machinery, useful when adapting the club lemma. MacDonald's Waterloo master's thesis has the details |
| Rabern, *Yet another proof of Brooks' theorem* | A short Brooks proof (arXiv 1409.6812); background for the recolouring tools |

Other entries worth knowing about: Gernert and Rabern's knowledge-based and computerised systems for graph-colouring proofs (MATCH 2007; Graph Theory Notes of New York 2008), an early precedent for this project's machine-assisted approach. Also the arXiv notes *An improvement on Brooks' theorem* (1102.1021) and *A note on vertex partitions* (1107.1735), which are early forms of the partition method.

### Work by others that builds on Rabern's

A citation sweep, Dec 8, grouped by the thread each paper continues. None improves the K5 bound at Δ = 9 or proves BK in general.

| Thread | Paper | What it does | Bearing here |
| --- | --- | --- | --- |
| Partitions and clubs (the K6 machinery) | Haxell, MacDonald, *Large cliques in graphs with high chromatic number*, [Discrete Math. 2023](https://www.sciencedirect.com/science/article/abs/pii/S0012365X22003879); MacDonald's [Waterloo MMath thesis](http://hdl.handle.net/10012/17820) (2021) | χ = Δ − t with Δ large implies K_{Δ−2t²−6t−3}; t = 0 reproves Cranston–Rabern and Mozhan. The thesis gives χ = Δ − 1, Δ ≥ 66 ⇒ K_{Δ−17} | Closest relative of the K6 argument; read it before writing up K6 |
| Δ = 9 structure | Galindo, McDonald, *On graphs with chromatic number and maximum degree both equal to nine*, [arXiv 2408.12693](https://arxiv.org/abs/2408.12693) | Results toward Cranston–Rabern's equivalent form (K3 ∨ E6) under criticality and forbidden-substructure conditions | Same target as M5/M6 from the local side; check overlap with our K3 ∨ E6 work |
| Δ = 9 structure | Galindo, McDonald, Shan, *Cliques and high odd holes in graphs with χ = Δ*, [arXiv 2508.02939](https://arxiv.org/abs/2508.02939) | χ = Δ (G ≠ complement of C7) forces K_Δ or an odd hole whose vertices all have degree ≥ Δ − 1 | A structural fact about every counterexample; possibly useful in the core |
| Large Δ (probabilistic) | Liu, Sun, Wang, Zeng [2603.16670](https://arxiv.org/abs/2603.16670) (Δ ≥ 5.3 × 10^6); Chen [2611.05423](https://arxiv.org/abs/2611.05423) (Δ ≥ 750) | Both use Cranston–Rabern's d1-choosability lemmas (Chen cites Lemmas 3.3 and 3.11) and the mule terminology | Chen's Hall-extension step is the template for the clique toolkit (part B, step 1) |
| List and DP versions | Choi, Kierstead, Rabern (Discrete Math. 2023); Dvořák, Mikšaník [2603.14427](https://arxiv.org/abs/2603.14427) | List BK and DP BK for very large Δ | Stronger-induction idea |
| H-free classes | Cranston–Lafayette–Rabern (P5, gem); Gupta–Pradhan (P5, C4), Discrete Math. 2021 and J. Appl. Math. Comput. 2021; Wu–Wu (P6, apple, torch) [2306.12062](https://arxiv.org/abs/2306.12062); Chen–Wu–Zhang (P6, C4, K7 or C5+) [2405.18455](https://arxiv.org/abs/2405.18455); [2607.12367](https://arxiv.org/abs/2607.12367) (P6, C4); Chen–Lan–Lin–Zhou (hammer-free; odd-hole-free); Chen–Lan–Zhou (P2 ∪ P3, house); Fiujlaali (diamond-free classes) | BK for hereditary classes, all via Kostochka's reduction to Δ = 9 plus d1-choosable configurations | No direct use. Each class result is a list of configurations excluded in a counterexample, so they are a source for the reducibility catalogue |
| Density of critical graphs | Gould, Larsen, Postle, *Structure in sparse k-critical graphs*, JCTB 2022 ([arXiv 2107.00976](https://arxiv.org/abs/2107.00976)); Postle (k = 5); Gao–Postle (k = 6, K4-free) | Kostochka–Yancey + ε for K_{k−2}-free k-critical graphs, proved for k ≥ 33 and k = 5, 6; open for k = 8 | The literature the M6 density attack must extend. Even the ε-gain is far below the average degree 8 the core needs |
| Hitting cliques and partitions | King, hitting maximum cliques with a stable set (JGT 2011, 2013); Rowshan, Taherkhani, [arXiv 2210.04967](https://arxiv.org/abs/2210.04967) | Sharpen Rabern's hitting-set lemma (King's 2⅔(Δ + 1) bound is in the dissertation); a BK-type partition into K_{p_i}-free parts | Background for the hitting-set route, now superseded by K6 |

**Coverage limits.** Semantic Scholar's citation data for the core papers was incomplete, and Google Scholar can't be queried from here. A future model should run a full "cited by" sweep from [Rabern's Google Scholar profile](https://scholar.google.com/citations?user=aZg5kIEAAAAJ&hl=en) for the four core papers: big cliques, the mules paper, partitioning and colouring, and the claw-free paper. One unrefereed preprint claims BK for 4K1-free graphs (Dhurandhar, arXiv 1801.01310); treat it as unverified.

### Recent work by Kostochka, Stiebitz and Haxell

| Who | Work | Bearing here |
| --- | --- | --- |
| Stiebitz, Schweser, Toft | *Brooks' Theorem: Graph Coloring and Critical Graphs*, [Springer Monographs in Mathematics, 2024](https://www.springer.com/book/9783031500640) (655 pp.). Ch. 4 Properties of critical graphs, Ch. 5 Critical graphs with few edges, Ch. 6 Bounding χ by Δ and ω | **The current reference text.** Ch. 6 almost certainly surveys BK, mules and the partition results with best-known proofs; Ch. 5 covers Kostochka–Yancey and Gallai-type density, the toolkit for M6. Get a copy first: a future model should read Ch. 4–6 before re-deriving anything |
| Kostochka, Schweser, Stiebitz | *Generalized DP-colorings of graphs* (Discrete Math. 2023, Rabern special issue); Stiebitz and coauthors, *Generalized DP-colorings of digraphs* ([arXiv 2509.17471](https://arxiv.org/abs/2509.17471), 2025) | Gallai-tree and variable-degeneracy theory for DP-colouring; background for the stronger-induction idea |
| Kostochka and coauthors | Edge lower bounds for DP-critical graphs (2026) and DP vertex-arboricity of sparse graphs ([arXiv 2607.08584](https://arxiv.org/abs/2607.08584)) | Density of critical graphs in the DP setting; the M6 literature |
| Bradshaw | *Density of list- and correspondence-critical graphs*, [arXiv 2608.06757](https://arxiv.org/abs/2608.06757) (v3 Nov 12, 2026) | **Directly continues Rabern's list-critical average-degree problem.** Every list k-critical graph (k ≥ 4) has average degree above k − 1 + 1/28, the first bound with a positive excess uniform in k; also holds for DP-colouring. Bears on Brian's "Rabern's problem" note and on the density endgame |
| Directed analogue | *(Δ − 1)-dicolouring of digraphs*, [arXiv 2507.10266](https://arxiv.org/abs/2507.10266) (2025) | Proposes a directed Borodin–Kostochka conjecture and proves it for large Δ via a dense decomposition lemma. A parallel to the large-Δ papers |
| Haxell, Wdowinski | *Degree criteria and stability for independent transversals*, J. Graph Theory 106 (2024); *Constructing graphs with no independent transversals*, Electron. J. Combin. 31(2) (2024) | Earlier sessions found that edge-adding tricks on a K8 fail exactly at Haxell's independent-transversal threshold (the "Kempe lock"). These papers characterise the extremal graphs with no independent transversal, which is what a proof that the lock cannot occur would need |
| Haxell and coauthors | Reconfiguration of independent transversals (Random Structures Algorithms, 2025); Graf, Harris, Haxell, algorithms for weighted independent transversals and strong colouring | Reconfiguration means moving between transversals by local swaps, which is the Kempe-chain question in another form. A possible tool for the K8 lock (M3) |
| Haxell, MacDonald | Large cliques with χ = Δ − t (above) | The partition-and-clubs machinery in Haxell's hands |

Kostochka's own recent work on BK proper is the reductions and lemmas already in use. The searches found no new Kostochka result at Δ = 9.

Rabern's code, data and unpublished BK notes are listed in §0.

## Sources

- Cranston, Rabern, Graphs with χ = Δ have big cliques, [arXiv 1305.3526](https://arxiv.org/abs/1305.3526)
- Rabern, Partitioning and coloring graphs with degree constraints, [arXiv 1202.5855](https://arxiv.org/abs/1202.5855)
- Cranston, Rabern, Conjectures equivalent to the Borodin–Kostochka conjecture that appear weaker, [arXiv 1203.5380](https://arxiv.org/abs/1203.5380)
- Galindo, McDonald, [arXiv 2408.12693](https://arxiv.org/abs/2408.12693)
- Chen, The Borodin–Kostochka inequality from degree 750, [arXiv 2611.05423](https://arxiv.org/abs/2611.05423)

### Status log

- **2026-12-11.** Path clubs, attack 2 (Cycle Pairing Lemma) is a dead end: in all 393 stored witnesses X's other three members at the exhausting send share at most 2 club neighbours, and from v3 on all three are arrivals (`trap-cycle-pairing`). Every survivor is the extremal case of CR Lemma 9, and CR's closing step (joinedness to the partner club) cannot apply to a path club, because a vertex of the active K4 has at most 3 P3-neighbours (`pathclub-survivors-L9-extremal`). Remaining attacks: rotation (attack 1) and K2 chains. Details: `research/pathclub/analysis/README.md`.
- **2026-12-11.** Path clubs, attack 1 (rotation): proved by hand a Rotation Lemma from minimality alone (`rotation-lemma`, argued; `research/pathclub/analysis/ROTATION.md`). It does not close the gap: as an engine constraint the C5 survivor v5#19 stays SAT, and as a tie-break it is almost never available because the rotated partition is strictly worse (`trap-rotation`). Two of the three cheap attacks are now dead; only K2 chains remain untried. Per the §9 gate, the next step is the M2a write-up (K6 conditional on triangle-only P3 active components) for Cranston.
- **2026-12-16.** (1) Path clubs, last cheap attack (K2 chains): dead by a short argument (`trap-k2-chains`). All three attacks of §9 step 2 have failed, so the §9 gate applies: write up M2a. (2) New history-free formulation of "avoid long cycles" (`research/static`): facts that hold in every minimum partition are imposed on every state of the move tree, with a new single-vertex minimality fact F6 (`minimality-single-vertex`, argued). Small runs are inconclusive: no contradiction to depth 2–3; the only small closed model found contains K7 (`static-closure-active-C5`, open). (3) Symmetric hunt: no counterexample among 289,756 circulants of degree 9 on n ≤ 120; the only 8-regular circulants on n ≤ 80 with χ ≥ 8 are K9 and C5[K3] (`circulants-bk-deg9`, computed). Sub-target noted: BK for vertex-transitive graphs at Δ = 9 (open below Δ = 13; follows from χ = 9 ⇒ K8 in that class).
- **2026-12-16 (later).** Path clubs, first positive result. Rabern's destroy lemma (thesis, "Destroying incomplete components in vertex partitions") kills long odd cycles in degree-constrained partitions by a swap at the first re-entry of a leftover component. Ported to Mozhan partitions (`research/swap/README.md`, all *argued*): (1) the multiset of component types is invariant under moves, so the partition can also be taken c-minimal (`component-types-invariant`); (2) two-for-one swap inequality (`two-for-one-swap`); (3) **Slot Lemma**: when x refills the slot y left in a P3 cycle, x ~ y or at least two neighbours of y have entered P3 in between (`slot-lemma`). Lemma 9′ for path clubs now reduces to excluding those two cases (E1, E2) over the 2k refills. Engine check: v5#19 stays SAT with the new constraints (918 s); its witness uses E2 with one named club-mate of y and one unnamed neighbour, which the history engine supplies for free. Next: impose Rabern's rule (mover not adjacent to the last arrival) and attack E1/E2 by hand or in the static engine, where unnamed vertices cannot move. `research/pathclub/run_swap.py` reruns all v5 survivors.
- **2026-12-16 (evening).** Refill anatomy (`research/swap/SAFE_SLOT.md`, argued): Lemma 4 (one-for-one swap with the component count) shows a club vertex with exactly two neighbours on the active cycle has ≥ 4 P3-neighbours. Hence the vertex that refills y's slot is of **type A** (adjacent on the cycle to y's two neighbours only; needs two more of its P3-neighbours to leave first, and two neighbours of y to enter) or **type B** (a twin of y: adjacent to y and both its neighbours). Lemma 5 pins the profiles of y's neighbours in the twin case. Static-engine checks: "every unmoved slot of an active C5 is threatened" and "a type B twin exists" are both consistent with the encoded facts and the catalogue at depth 1; depth 3 did not converge. Lemma 9′ for path clubs now reads: beat type B twins and bound type A cascades.
- **2026-12-16 (night, four parallel agents).** (1) *Referee* (fresh agent, own code): Lemmas 1–5, Slot Lemma, Cor. 4.1–4.2, F6, Rotation read line by line, no error; 0 violations on 349,237 σ-minimum partitions of 649 small vertex-critical graphs; two wording fixes applied. (2) *Size first* (`research/swap/SIZE_FIRST.md`, argued, not yet refereed): part sizes are move-invariant, so take |S3| maximum first. Then every outside vertex closes an odd cycle with S3 (C1), and **the first refill of any move sequence is a twin move** (C4): the entering vertex is adjacent to the one that left. Type A refills cannot come first. K6 now reduces to the **Twin Lemma** (a move rule that never forces a vertex into the leftover of a neighbour) plus an audit that CR Lemmas 5–9 only compare equal-size partitions; the 17,376-instance computation and the triangle-only hypothesis would no longer be needed. (3) *Twins* (fork A): a twin move is a symmetry of the minimum partition when y has 3 neighbours in x's part, so only a rule can avoid it; Lemmas S, T1–T4. (4) *Cascades* (fork B): under plain σ type A survives by time-reversal duality (`type-A-plain-sigma`).
- **2026-12-16 (late, referee round 2).** Size-first and the twin lemmas read by the referee agent (`research/swap/agents/referee/REPORT2.md`). C1–C4 correct; 0 violations in 133,883 Π-minimum partitions and 216,085 simulated refills; all 138,770 first refills are twin moves. Corrections: a Π-minimum partition need not be σ-minimum; `static.py` (F6 in all directions) cannot be mixed with size-first; C5's step to CR's Lemma 9 for 3-part clubs is not established; fork A's T4(c) has a gap; "no static argument excludes the twin" was an overclaim. Thin: no refill of a cycle of length ≥ 5 in any simulation, so long cycles rest on the reading alone.
- **2026-12-16 (night, static test of the exit rule).** `research/swap/twinall/`. (1) *Computed:* on an active C5 every unmoved vertex can have a pure type B twin without violating the encoded static facts (clean witness, 26 named vertices), so "let a twin-free vertex leave" cannot be justified statically. (2) *Argued:* **Blocker Lemma**: at the first refill of D − y from a K4, an unmoved member other than the refiller with a neighbour in D − y that is not exactly the two ends is moved by S3F instead. (3) *Computed:* on C5 it is infeasible that every slot has a pure twin with a non-blocker mate (M = 48, no catalogue, no T2). So some y can leave such that a pure twin refills only in the third activation of its club, as its last unmoved vertex. Not covered: impure twins (run not converged), longer cycles, and the three-activation cascade itself, which is the shape of the old path-club survivors.
- **2026-12-16 (late night, pure twins).** `research/swap/twinall/README.md` §4, all *argued*, no second reading. **Mate-twin Lemma:** if the pure twin x of y has an unmoved club-mate w adjacent to y that is a blocker, x is never first to refill D − y: otherwise y and the first two arrivals into x's club form a K6 with the club. **Structure Lemma:** if every unmoved vertex of an active long cycle has a pure twin, two consecutive twins are club-mates (hand proof for all odd L ≥ 5 without T2; for L = 5 also CP-SAT INFEASIBLE at M = 48). **Theorem:** every active long cycle has an exit y after which no pure twin of y makes the first refill (rule R2′). The three-activation cascade of the previous entry does not exist. Left for long cycles: impure twins (extra P3-neighbours that leave first) and refills that are not first.
- **2026-12-17 (referee rounds 3–4; Lemma A).** (1) Referee round 3 (`research/swap/agents/referee/REPORT3.md`): Blocker Lemma, Mate-twin Lemma, Structure Lemma and the R2′ theorem read as correct; no small-graph instance to test them. (2) New, `research/swap/twinall/ADJACENT.md` (argued; referee round 4 read it as correct and tested it): **C1 needs only that |S3| is maximum, not σ**, so any admissible exchange keeping |S3| can be followed by C1 (136 million checks on non-σ-minimum partitions, 0 violations). **Lemma A:** pure twins of two consecutive vertices of the active odd cycle are adjacent (31 million pairs on triangles and 5-cycles in small graphs, all adjacent; controls fail). **Theorem P:** an active long cycle cannot have a pure twin at every non-entrant vertex, so "let a vertex with no pure twin leave" is always available; static, no S3F, no ω bound. This supersedes the Dec 16 witness and makes R2′ unnecessary for pure twins. (3) Impure twins (extra P3-neighbours): Lemma A′ forces consecutive twins adjacent unless their extras are linked at odd distance (e.g. one K2 club serving a whole cycle); with a blocker mate, two of the arrival orders are dead (K6; induced K3 ∨ P4 or K3 ∨ C4), the rest open. Impure twins are released when their extras exit, e.g. by a forced exit after a K2 club is refilled, so these refills of long leftovers need not be first.
- **2026-12-17 (afternoon: CR audit under size-first).** `research/swap/SIZE_FIRST.md`, last section. Read through a summarising web reader (not verbatim): in Cranston–Rabern §2, σ-minimality is used directly only in Lemma 4(1) and 4(2), both of which keep every part size; Lemmas 5–9 and Theorem 3 use colourings, earlier lemmas, reversal and maximality of the sequence. So the conditional K2-club Lemma 9′ carries over to size-first partitions (`k2-club-under-size-first`, argued; its finite check cannot be re-run, the code is not in the repo). Also Lemma E (`exhausted-triangle`, argued): at an exhausted triangle the third entrant is adjacent to both original club vertices unless later arrivals interfere. **Where the K6 programme stands under size-first:** long cycles: pure twins excluded (Theorem P); open: impure twins and non-twin refills, both of which need another club to be entered twice in between. K2 clubs: conditional lemma only for "all active P3 components triangles"; with long cycles as feeders it has to be redone. The missing tool is an engine that checks size-preserving exchanges exactly on a named local structure.
- **2026-12-17 (late afternoon: exchange engine).** `research/swap/twinall/xch.py` checks exactly every size-enlarging exchange of up to two named P3 vertices on a candidate structure and cuts it off with a nogood (CEGAR). Self-test on small random graphs: no false report on true size-maximum partitions, an exchange found on every partition one below the maximum. Unaided (not told Lemma A) it makes "a pure twin at every vertex of an active C5" INFEASIBLE in one round, by a one-out-two-in exchange smaller than Lemma A's. With impure twins and a named K2 club the loop did not converge in 12 rounds. The engine sees a single moment; the open cases need several moments linked by moves, which is the next build.
- **2026-12-17 (evening: one-moment routes closed).** `research/swap/twinall/EXIT.md`. Tested with the exchange engine whether an exit rule can keep twins of long leftovers from ever being released, and whether a non-twin refill of a long leftover is excluded at the moment it happens. Both are *consistent* (candidate structures survive every encoded fact and every exact exchange checked), except the single pattern where all four unmoved vertices of a C5 serve one leftover. Negative result: no argument that looks at one partition closes the path-club gap with the facts we have; what is left must link several partitions through moves, as the November triangle-club check did.
- **2026-12-18 (history engine).** `research/swap/hist/`: several partitions of one named graph linked by moves, each checked against all facts and exact exchanges. Validated against the one-moment results; two modelling errors found and fixed on the way (they had given false INFEASIBLE answers, not reported). First scenario, the simplest way an impure twin refills a 5-cycle's leftover (extra in a K2 club, leaves the triangle into the twin's club, S3F fails, twin enters): **consistent**, also when both triangle exits release a twin. INFEASIBLE once a mate of the twin is bound to the same leftover (Lemma Q / Q′, now with hand proofs) or both mates to the leftover edge of the triangle. So a *forced* refill needs a mate bound to another leftover, whose history must be added to the scenario; the check is not yet local. New small fact: three consecutive pure twins in one 3-part are impossible.
- **2026-12-18 (evening: canonical exit).** `research/swap/hist/CANONICAL.md`. *Negative, computed:* the forced first refill stays consistent one level down (scenario W, mates bound to other leftovers, also with their twin edges; one configuration not converged); an exhausted 5-cycle is consistent as a single picture for every exit order; one canonical swap is consistent (`forced-refill-level-one`, `exhausted-cycle-static-consistent`). *Argued, not read:* Parity Lemma (an all-entrant cycle has a mate edge), a new exit rule (the unmoved neighbour of the latest entrant leaves) under which each refill is one of four named neighbours of the previous entrant, origin parts alternate, and the exhausting entrant is a mate of the first entrant (`canonical-exit`); Lemma G, a position of Lemma S, which forces either a fourth own-part neighbour of the first entrant or a second club drained late (`waiting-mate-swap`). *Argued and computed:* the chain of immediate swaps cannot exhaust a path club (`all-swap-chain-impossible`; PURE4 INFEASIBLE in round 0). Open: histories with other moves between an exit and its refill. An earlier hand claim (K6 from two activations) could not be reconstructed and is dropped. 80 claims.
- **2026-12-18 (afternoon: Rabern's proof read; Lemma H).** `research/swap/hist/CANONICAL.md` §7–§10. (1) Read Landon Rabern's own proof of the destroy lemma (`Research/thesis/VertexShuffle.tex`, Lemma HeightFunctionLemma) and the outline of Theorem 2.1 of arXiv 1202.5855: his partitions are of all of V(G) and minimise σ + |V_3|, so every exchange is a competitor; his mover is never adjacent to the last arrival. Hand count in his framework: a pure twin coming out of a K4 is still a tie (+2 for the twin, −1 for each ejected common neighbour), so his argument does not kill the E1 case either; the K2-club proof's club-local reduction is the route that fits. (2) *Argued, not read* (`returning-mate-other-club`): Lemma H, the mate that would exhaust a canonically consumed club is bound to a second club B, not to the club itself; rules for when its K4 can be active; in the last K4 with both mates present there is a K5 through the first entrant. Two fully determined sub-scenarios of the proof computed INFEASIBLE. (3) *Computed, negative* (`closure-skeleton-consistent`): the four-moment skeleton of such an exhaustion is consistent. Next: the club-local computation for a P4 club (clubs E, X_1..X_3, B). 82 claims.
- **2026-12-18 (late afternoon: Proposition D; σ-exchanges).** `research/swap/hist/CANONICAL.md` §10. *Argued, read by nobody, not computed* (`mode-II-impossible`): under canonical exit the vertex that exhausts a path club is the only unmoved vertex of its K4. The proof is an equal-size exchange (the two club-mates into P3 as a K2, the two ends of the leftover out), a tie, Lemma 4 in the tie partition, and the Pin. What is left of path-club exhaustion under canonical exit is "mode I": the first entrant's club at its third activation, two of its vertices sent into the same P3 club. *Computed* (`sigma-exchange-engine`): `hist.py` now finds exact equal-size exchanges that lower σ; self-test 0 false reports on 435 optimal partitions, 4,361 of 4,914 non-optimal ones caught. *Argued, partly computed* (`mode-I-np-first-impossible`): mode I is impossible when np leaves first (Proposition E; needs Lemma H and B long), and when np leaves second a single named configuration remains (§11). The engine got the component form of Lemma 5(a). 85 claims.
- **2026-12-18 (evening: stocktake; Theorem T).** `docs/STOCKTAKE_2026-12-18.md` lists the chain to K6 and its gaps. *Argued* (`path-club-not-exhausted-twin`): the configuration left in the afternoon is impossible (Proposition F: an 8-colouring at the moment np leaves), so under S3F, the K2 preference and canonical exit a path club whose first refill is a twin move is never exhausted. Open for path clubs: a first refill that is not a twin move. Open for M2 as a whole, and now the heaviest gap: the K2-club lemma assumes no long cycle is ever active and has to be redone. Engine: recolouring exchanges and the component form of Lemma 5(a) added, self-test extended to graphs on 10 vertices. 86 claims.
- **2026-12-18 (night: twin assumption removed).** `CANONICAL.md` §14, argued, unread (`path-club-not-exhausted`): with a rule for which end leaves a fresh cycle (prefer an exit whose arrival club is not joined to the entrant), the exhausting vertex is never bound to the club itself, with no assumption on the first refill (Lemma H′; two-moment scenario INFEASIBLE, and consistent without the rule). So Theorem T holds without the twin assumption: no path club on 4 or more vertices is exhausted. A referee agent is reading §1–§12 and running the must-fail test (`research/swap/agents/referee/REPORT5.md`). 87 claims.
- **2026-12-18 (night: referee round 5).** `research/swap/agents/referee/REPORT5.md`: an independent agent read `CANONICAL.md` §1–§12 and could not break the chain Lemma R → Lemma H → Proposition D → Propositions E, F. One gap (every K4 was assumed to have a moved arrival; fixed by a start convention whose compatibility with the 3-part Lemma 9 and the K2-club lemma is open), two harmless sentences corrected. Own code: 0 violations of the Pin, Lemma 5(a) and Lemma G on 324,142 size-first partitions (Lemma G fails 1,433 times on non-optimal ones); 1,261,400 rule-following walks with 0 exhaustions but only 4 long refills. Must-fail test: no power, since the small examples have no path component on 4 or more vertices. §14 (Lemma H′, rule C′) was then read too: correct, two wordings fixed; the engine's refutation of its scenario uses K6 cuts, so the ω-free claim rests on the hand proof.
- **2026-12-18 (late night: gaps 1, 5, 6).** (a) `docs/LEMMA9_AUDIT.md`: Cranston–Rabern §2 read from the PDF; Proposition L9 (no 3-part club is the first to be active four times) for a 3-part, K2 or path-club partner; the start convention and the rules shown compatible. Argued, unread. (b) `research/swap/hist/K2X.md`: club-local recomputation of K2-club exhaustion with nothing assumed about the rest of P3 (floats in `hist.py`, new): 189 cases, 137 refuted by facts, 32 more by exchange/catalogue/K6 cuts, **20 consistent**. Consecutive links and two exit rules remove none of the 20. The K2 lemma with long cycles present is therefore still open, now as 20 named histories. 90 claims.
- **2026-12-19 (early: second pass on K2 clubs).** `research/swap/hist/K2X.md` §8. New, all argued by one author and unread: tie closure in the engine (an exchange that keeps sizes and σ leads to another minimum partition, where Lemma 4 and all exchange facts hold again; `tie_selftest.py`), Lemma λ (with the fewest degree-8 vertices in P3 at the start, every vertex that leaves P3 has degree 9), departed originals of a sending K4, ghosts (named vertices that may be absent), the activation between two sends as a listed partition. Computed: 184 of the 189 club-local cases of a K2-club exhaustion refuted, **5 consistent** (I 4, I 8, II 13, II 17, II 62). 92 claims.
- **2026-12-19 (day: third pass on K2 clubs).** `research/swap/hist/K2X.md` §9. **All 5 remaining club-local cases are refuted, so all 189 are**: computed with one implementation, case splits by hand, read by nobody. New, argued and unread: a short proof of Lemma 6(a) (colouring only); *virtual moves* in the engine (an uncoloured vertex with exactly 3 neighbours in another 3-part may move there and any of the three becomes uncoloured; the partition is again minimum; `vm_selftest.py`: no report on 1,787 minimum partitions, 68,406 moves looked at); F6 in every view and after every tie; the club C that both exits join as listed partitions (variants i, ii; sub-cases by listed roles in C); the split by a third activation of C, with its K4 {x, a, b, c3} as a listed partition. I 4 falls to virtual moves alone. I 8, II 13, II 17, II 62 fall to the sub-cases of C; the decisive sub-case (no other arrival, no listed role in C) is refuted at round 0 once the third activation is listed, and for I 8, II 13, II 62 it has a hand proof from Lemma 6(a) (one sub-case of II 62 excepted). Negative: tie closure at depth 3, virtual moves at depth 2 and the K4 of the club c1 joins do not decide I 8 or II 17. With this, every link of the chain to K6 (Lemma 9′ in the form "no club is the first to be exhausted": Proposition L9, Theorem T′, the K2 computation) has an argument or a computation; none has been read by a person, and the K2 link has no second implementation. 94 claims.
- **2026-12-19 (afternoon: Lean and referees).** Asked whether the K6 chain is proved and to verify it in Lean. It is not proved. (1) **Lean:** Lean 4 was built here from source (the release host is not on the allowlist; the owner approved the build). `lean/BK/Lemma6a.lean` (Lemma 6(a)), `lean/BK/Static.lean` (component form of Lemma 5(a), degree bounds) and `lean/BK/K6Statement.lean` (the target statement, as a definition) compile with no error and no `sorry` (`lean/check.log`; core only, no Mathlib). That is the colouring lemmas that need no minimality, nothing more; `lean/README.md` lists what a Lean proof of the theorem would need. (2) **Three referee agents** (reports `research/swap/agents/referee/REPORT6_T.md`, `REPORT6_L9.md`, `REPORT6_K2.md`), each fresh and adversarial: none broke its link (Theorem T′; Proposition L9, D4, start convention, rules, Lemma λ, departed originals; the reduction to 189 cases, the sub-case splits and the model). Corrections made: the statement of T′ (hypotheses added) and the rule set (FE does not override rule C′); the path-club bullet of the audit (needs parity AND the inner-vertex argument); two stale engine results in `CANONICAL.md`; the departed-originals statement; **one unsound constraint in the engine** (ghosts of two kinds ordered as one; it affected only III 15, which is still refuted after the fix, `logs/k2x_III15_name2.log`). Still unaudited by anyone but the author: how cuts become clauses in `hist.py` (I 4 and 31 base cases depend on it); a fourth referee is on that. All readings are by agents; no person has read anything.
- **2026-12-19 (evening: the engine's clauses were unsound; fixed; everything re-run).** A fourth referee agent audited how cuts become solver clauses (`research/swap/agents/referee/REPORT7_NOGOODS.md`) and found **four unsound constructions in `hist.py`**, each demonstrated by a true partition of a real graph that a clause forbade (an absent ghost or pool vertex as a mover; an unguarded edge between two re-homed hidden floats; non-edges inside P3 after a tie exchange; a cache key without the moment). Reproduced by the author (3,979 of 18,756 clauses falsified before the fix, 0 of about 130,000 after), fixed, and the referee's differential test is now `research/swap/hist/clause_selftest/`. **The whole K2 computation was re-run with the corrected engine: 189 of 189 refuted** (`research/swap/hist/k2x_final4.sh`, `K2X.md` §11). Engine results quoted in `CANONICAL.md` that needed cuts have NOT been re-run (its §17); Theorem T′ does not rest on them. Lesson recorded: the self-tests before today tested that true partitions raise no report, never that the clauses derived from false witnesses are true; one referee with that brief found in an hour what three passes had not.

- **2026-12-19 (night: Konigsberg as compile loop; exchanges in Lean).** (1) The Konigsberg repository's CI built the colouring lemmas (entry `Literature/Coloring/CranstonRabern_PartitionColoringLemmas`) with the pinned Lean 4.31.0 toolchain, and a first mathlib layer (`bk/scratch/Mozhan.lean` there: Lemma 6(a) for a `SimpleGraph` that is not 8-colourable, the partition structure, the potential) compiled on its first run. The owner pushes a bundle with one command; the public CI log is read from here. (2) **New in Lean, `lean/BK/Exchange.lean` (core, compiled with the source-built Lean only so far):** the first statements that use minimality. An exchange of the uncoloured vertex with a vertex of a part keeps a size-first minimum; the virtual move is an instance; no exchange lowers σ; a neighbour of u in a part where u has three (two) neighbours has at most two (one) neighbours there; every vertex of a 3-part has two neighbours in P3. Minimality is stated by injections, finiteness as Dedekind finiteness; the equivalence with the counting form is not formalised. Lemma 4 (K4 or odd cycle) is still an input: it needs Brooks' theorem for maximum degree 3, which Mathlib does not have. Nothing about move sequences is in Lean. Claim `exchange-lemmas-lean`. No status in the chain changes: steps 1, 2, 4 argued, step 3 computed, nothing read by a person.
- **2026-12-19 (late night: plan; push access; CI as compiler and computer).** The stock and the plan are `docs/bk/PLAN.md` in Konigsberg (branch `bk-k6-at-nine`): must-fail audit on M7,2 and C5[K3] first (A1), then a second implementation of the 189 club-local cases as plain CNF with checked proofs by a session that has not seen the engine (A2), a test instance with a long path club (A3), the paper (A4, to Dan Cranston only after A1 and A2), Lean incrementally (A5); a bounded probe on the next rung (Theorem H, ω = 8). The author's estimate that the chain survives an expert reading unrepaired is not better than even. `lean/BK/Exchange.lean` now also compiles with the pinned toolchain, as Konigsberg's `Areas/Coloring/Mozhan` under the axiom gate. The session can push to both repositories since this evening (Claude GitHub App), so bundles are no longer needed; Konigsberg's `bk-compute` workflow runs bkdb computations on GitHub runners.
- **2026-12-20 (UTC, early): merge; author's re-read; the must-fail test.** Konigsberg's `bk-k6-at-nine` is merged into its `main`; the K2 computation was reproduced on GitHub runners (120 + 102 verdict lines identical to the committed logs, about 10 minutes a stream; same implementation, so a reproduction only). **Re-read by the author after loss of context** (weak evidence, not an independent reading): `docs/K6_REDUCTION.md` §2–§6 against a fresh summary of Cranston–Rabern's Section 2, and `research/swap/hist/CANONICAL.md` §1–§4 and §8 up to and including Lemma H (named neighbourhood, Parity Lemma, Lemma R, Lemma G, Proposition C, Pin, S_n, Lemma H): every step was re-derived and no gap was found. §8 after Lemma H and §10–§14 were not re-read. **Correction to the plan:** the 'must-fail audit' of the first version of `docs/bk/PLAN.md` was wrong. C5[K3] with parts (3,2,2) is not a must-fail instance (the analogue of the conclusion, ω ≥ 5, is true there); M7,2 with (2,2,2) excludes only three bipartite parts; 9-chromatic graphs with ω ≤ 5 have Δ far above 9. No must-fail instance for the (3,3,2) chain is known, so that test has little power against the whole chain, not only against T′. It is replaced by a transfer audit (for each lemma, the first step that uses Δ = 9 and the first that uses two 3-parts).
- **2026-12-20 (UTC): the hand arguments re-derived by the author without memory of writing them; an independent implementer started.** Re-read line by line, each step re-derived from the statements before it (the session's context had been reset, so this was a reading, though by the same model: weak evidence, not the second reading the rules ask for): `research/swap/hist/CANONICAL.md`, the whole chain of Theorem T′: §1 (named neighbourhood, Parity Lemma), §2 (Lemma R), §3 (Lemma G), §4 (Proposition C), §8 (Pin, S_n, Lemma H, the K2 preference giving b1 ≁ b2), §10 (Proposition D, all eight steps including the edge count k + k_1 = 6 and the tie partition), §11 (Proposition E; the three-way split for the order (e, np, n); the configuration left; Proposition F), §14 (rule C′, Lemma H′ steps 1–3 and 5). `docs/LEMMA9_AUDIT.md` §3 (Proposition L9, including the parity and inner-vertex argument for path clubs) and §5 (the rules), and `docs/K2_CLUB_LEMMA9P.md` §4.2 (Lemma 6-S, both steps). **No gap found.** Not re-read: Cranston–Rabern's Claims 1–5 as applied in L9 (read by a referee agent), §8 of CANONICAL after the K2-preference paragraph and §13 (not in the chain), the K2 case list (`K2X.md` §1) and the hand lemmas of `K2X.md` §9. A2 of the plan has started: an agent that may read only the documents (not `hist.py`, `k2x.py` or any log) is deriving the K2 case list on its own and building its own constraint model; its report will be added when it arrives. Why the K6 chain is still not proved, in one line: every step is written and none has been checked by anyone but its author, and the K2 step is a computer search with one implementation whose clauses were unsound in four places until 19 December.
- **2026-12-20 (UTC): second implementation of the K2 computation; what carries it; first hand proofs.** (1) *Computed, second implementation* (`research/swap/agents/implementer/`, `k2-second-implementation`): an agent given the documents and not the code wrote its own enumeration and CP-SAT model; every case of its list is refuted in its model (191 of 206 by static facts with ω ≤ 5, 11 after naming later club members, 4 with virtual moves; no catalogue). Its pattern-III count (82) differs from `k2x.py` (80); compared by program, no case is missing: `k2x.py` does not order two arrivals and carries 17 impossible cases (`research/swap/hist/ablate/compare_lists.py`). Not blind, model unread. (2) *Computed* (`k2-anatomy`, `K2X.md` §12): of the 189 cases 151 fall to the static facts alone, 27 more with K6 cuts only, 4 more with the catalogue, 7 need exchange cuts or virtual moves; Lemma 6(a) is the fact that matters most. (3) *Negative:* the path-club proof does not transfer to K2 clubs. On a triangle the two-for-two swap of Lemma G is a tie in σ where on a long cycle it is a drop, and the exchange of Proposition D loses 3 edges instead of 4. (4) *Argued, unread* (`docs/K2_HAND.md`, `k2-pattern-I-by-hand`, `ping-pong-k6`): by hand, with views, Lemma 4, Lemma 6(a), Pairing and club dynamics only, **pattern I (36 cases) ends in an explicit K6 or a count contradiction, and pattern III does except when its club is active once between the first triangle and its first send and b moves to the other part**; every K6 is a K2 component of P3 joined to a K4 of a 3-part. Pattern II is open by hand. The ping-pong lemma is the agent's (its appendix A), re-read by the main author. (5) Two static lemmas recorded (`k4-three-common-neighbours`): a K4 has at most 3 common neighbours (Cranston–Rabern's join lemma), a triangle at most 5 (computed from the catalogue); not used yet. Nothing here has been read by a person.
- **2026-12-20 (UTC, later): the implementer's final report.** `research/swap/agents/implementer/REPORT.md` replaced by the final version (appendix A′: pattern II with b returning to the mates' club; appendix B: cases empty by Binding; appendix D: its pattern-III list). Consequence for `docs/K2_HAND.md`: one case of Proposition I's first proof was empty (a moving to R's part always joins R), the proof is now four cases; 103 of the 189 cases are covered by argument. Its two-entry control is infeasible in all 14 pattern-I cases tried, which supports "two mates never enter a K2 club one after the other" or means one of its stage 3a constraints is unsound; not decided.
- **2026-12-20 (UTC, evening): the K2 lemma reorganised around one lemma; 149 of 189 cases by hand.** `docs/K2_HAND.md` §1a, §3a, §3b (argued, unread; `k2-witness-lemma`). (1) *The reduction:* three entrants from two 3-parts, so one club R sends two K4-mates into the club of Z; Cranston–Rabern's Lemma 9 counts sends (a K2 club has only two), the K2 lemma counts entrants. (2) **Lemma S:** if the K4 that sends the second mate has another member that never moved, that member is adjacent to both vertices of the K2 component the mate enters (Pairing), and two uses of Lemma 6(a) make the component joined to the K4: K6, with no exits, coincidences or patterns. (3) What is left is the extremal club: R at its third activation, with a third send before (X1) or between (X2) the two. Done by hand there: all of pattern I, all of pattern III (the sub-family open this morning ends in T3 joined to a K3 club), pattern II with j = 1 by the ledger of e1 (count contradictions, K6s, and Lemma X). Pattern II with j = 2: exits (0,1) and the cases where a or b is the arrival in between (Lemma S′: Z joined to R's first K4). **Open by hand: 40 of the 189 cases, all pattern II with j = 2** (exits (0,0), (1,0), (1,1) apart from those). (4) *Tool:* `research/swap/agents/implementer/oracle/` asks the second implementation which edges are forced when the K6 clause is removed; used to test Lemma S (never refuted in 78 cases) and to see that the last stage-3a cases are infeasible without any K6 clause.
- **2026-12-20 (UTC, night): a hand argument for every K2 case.** `docs/K2_HAND.md` §3c closes the last family (mates first and third, their club active in between), so the note now argues "no K2 club is the first to be exhausted" with no computation (`k2-lemma-by-hand`, **argued, unread, one author, one day**). New tools there: Lemma S′ (two witnesses at the first send give Z joined to R's first K4), F6 (a or b with two neighbours in R's K3 gives K6, so a and b never arrive at R), Arrivals for non-consecutive mates from 6-S(b), Lemma X2, and the ledger of b at T1. Tested against the second implementation without the K6 clause (`oracle/x2checks.py`): F6 never satisfiable against in 116 tests, Lemma S′ never unforced. What this does not give: nobody has read it; the extremal part is a nested case analysis in which one empty case was already found once; no test checks that its cases are all the cases. Structure of the K2 lemma as it now stands: (1) three entrants, two parts, so one club R sends two mates; (2) R at its second activation: Lemma S, six lines; (3) R at its third: about three pages of ledger cases. (1) and (2) are short enough to be checked in minutes; (3) is not.
- **2026-12-20 (UTC, late night): one shape for the three exhaustion lemmas; the extremal step is not unified.** `docs/SENDER.md` (argued, unread; `sender-theorem-shape`). (1) Theorem T′ restated as P (Parity, Lemma R) → B (Lemma H′) → W (Witness) → X1, X2 (Propositions E, F), next to the K2 lemma in the same steps; W is stated once for every length, with Lemma S and Proposition D as its two endings after a common first part. Nothing in T′'s proof changed. (2) New, receiver-independent: every member of an active K4 is *homed* (exactly 3 neighbours in the other 3-part, a club it may move to) or *paired* (2 neighbours in P3, the ends of one component); Lemma V (a homed member's virtual move makes its home's vertices views), Lemma W (a paired member adjacent to the first mate is adjacent to the other end), **Lemma H6** (in the extremal case the six vertices that are ever in R form a K6 once an arrival is homed at the right moment). For K2 receivers these give exit-free arguments (Corollary U) for all of X2 with consecutive mates and part of X1. (3) **Negative:** a single argument for the extremal step, for paths and K2 clubs together, was looked for and not found. The path endings (Lemma H′ step 5, Proposition E steps 4–5, Proposition F) use that the two ends of a path are not adjacent; for K2 clubs those statements are false and the cases are closed by K6s that involve the receiver's exits. (4) Test of Corollary U1 in the second implementation (virtual moves on, K6 clause off): never violated in 256 tests; the hypothesis is satisfiable, so the test informative, in 9 of 128 cases.
- **2026-12-20 (UTC): literature check.** `docs/LITERATURE.md` (`literature-check-2026-12-20`, evidence; made from abstracts, search extracts and machine summaries, about ten searches). (1) **The claim χ ≥ Δ = 9 ⇒ K6 was not found in the literature.** It is the Δ = 9 case of Conjecture 1 of Cranston–Rabern (arXiv 1305.3526: K_{Δ−3} whenever χ ≥ Δ), which they say is open for Δ ∈ {6, 8, 9, 11, 12}; their Theorem 3 gives Δ − 3 only for Δ ≡ 1 (mod 3) and Δ − 4 otherwise, so K5 at Δ = 9, which Galindo–McDonald (2024) still give as the known bound. Mozhan's ⌊(2Δ+1)/3⌋ needs Δ ≥ 10. (2) The framework is Cranston–Rabern's and requires r_i ≥ 3; a part with r = 2, the size-first potential and everything built on them here were not found elsewhere. (3) **Not new:** both static join lemmas follow from Cranston–Rabern arXiv 1203.5380 (Lemmas 3.3, 3.10), and the published triangle statement is stronger than the one computed here; `k4-three-common-neighbours` is now `known`. (4) To check: Mozhan 1983 itself; Rabern 1202.5855 Theorem 2.1 against `K6_REDUCTION.md` §3; ask Dan Cranston whether the Δ = 9 case has been claimed.
- **2026-12-20 (UTC): correctness check of the K2 hand argument.** (1) **Referee report 8** (`research/swap/agents/referee/REPORT8_K2HAND.md`, an agent that did not write the notes; `k2-hand-referee-8`): `K2_HAND.md` §1a–§3c and `SENDER.md` §3, §4 (L = 2), §5.1 read line by line; **no mathematical error and no missing case found**; the 15 edges of every claimed K6 are listed with reasons; D4, 6-S(b) and the implementer's appendices A, A′, B re-derived. Found and repaired: four wording errors (Lemma S step 1 did not say "at m2"; "never moved" where "in P_1 since m1" is meant, three places; the 189/191 sentence; a relabelled case in §3c), three presentation gaps (Arrivals cited before its definition; the b-ledger written for d(b) = 9 only; a citation in `SENDER.md`), and **one over-statement: the boxed Sender Theorem** claimed more than is argued for a K2 receiver whose mates are the first two entrants; it now says "as the first bad event". One sharpening (U2′): X1 with both arrivals paired at T is a K6 with no further hypothesis. (2) Its machine test: K6 clause off, only the K6s named by the hand proof forbidden: all 206 cases of the second implementation infeasible (power on 21 cases; one case, III-109, needed a fact the model lacks, and the model's candidate there is not a history). (3) **The main session re-read §1a–§3c line by line** in a fresh context: no error; three justifications that were missing from the text were written out (a view has at least 3 neighbours in each 3-part; why e3 has exactly its mates in P_0 at T3; why α is an original). Also re-read: 6-S(b), Lemma S, Proposition I, §3a, §3b, §3c. (4) Literature cross-checks: `docs/LITERATURE.md` §5, §6. **Standing:** two model readings and two engines agree; no person has read it; Lemma 4 under size-first, the existence of a rule-following sequence, Proposition L9 and Theorem T′ were not re-checked in this round (earlier referee rounds 2, 5, 6 covered them, also by agents). Status of every claim unchanged: argued.
- **2026-12-20 (UTC, later): Lean, the witness layer.** Asked to complete the Lean proof and verify. **A Lean proof of χ = Δ = 9 ⇒ K6 does not exist and was not completed; what was added is one layer.** (1) `lean/BK/Witness.lean` (core Lean, about 600 lines, no `sorry`; `lean/check.log`, `lean-witness-layer`): for a *view* (one uncoloured vertex, the rest covered by three properly coloured sets) the tools **(J)** (`View.join`: Lemma 6(a) with the count of at most four neighbours), **(P) Pairing** (`View.pair`) and **6-S(b)** (`View.six_Sb`, both colouring steps; the degree count is a hypothesis); and, from static adjacencies plus views, the K6 of **Lemma S** (`lemma_S`), **Lemma S′**, **Lemma K** (also Proposition III and §2 (i), (iii) j = 2), **Lemma X = X2** (also §3a) and **D4**. `Graph.hasClique_of_isK6` links to `K6Statement.lean`. Lemma S compiled as the note states it: four views and eleven adjacencies, no extra hypothesis. (2) `lean/BK/WitnessSanity.lean`: the hypotheses of the five K6 lemmas hold together in K9 (`noCol9`: K9 has no 3 + 3 + 2 colouring), and (J) fails in a 3-colourable graph, so the hypothesis is needed. (3) Konigsberg: the same text is `Areas/Coloring/Mozhan/Witness.lean`, with `lemma_S_simpleGraph` (not 8-colourable + the views ⇒ `¬ G.CliqueFree 6`) and `WitnessSanity.lean`; **CI green on `e6922ee`** (Lean 4.31.0, Mathlib, live axiom gate on 11 new theorems: the standard three axioms). One CI failure on the way: a core list lemma used for `noCol9` is not in Lean 4.31; there it is proved from Mathlib's cardinalities. (4) **Not formalised:** that the views exist with the stated properties, i.e. the move sequence and its invariants, Lemma 4 under size-first (needs Brooks' theorem for Δ ≤ 3), the ledgers of `K2_HAND.md` §2–§3c, appendices A, A′, B, Proposition L9 and Theorem T′. `lean/README.md` lists this with a rough size. Statements unread by a person (`READING.md` unit 11 in Konigsberg).
- **2026-12-20 (UTC, later still): Lean, the move sequence as a structure.** Asked to finish the proof. **It is not finished: neither a Lean proof of K6 at Δ = 9 nor one of the K2 lemma exists.** What stands in the way is recorded in `lean/README.md` ("What is NOT checked"): for the status *proved*, a person's reading; for Lean, the rest of the formalisation. Added (`lean-history-layer`): (1) `lean/BK/History.lean` (core Lean, about 600 lines, no `sorry`): the structure **`Hist`**, a move sequence of length N (parts and active component at each time; one vertex of the active component moves per step and nothing else does), with the inputs of the notes as fields (the active component is a whole component, and a clique in a 3-part; (V); (C); the profile (3,4,2)). Proved from it: (D) departure (`Hist.club_after`) and entry (`Hist.enter`); **Lemma S with no view among its hypotheses** (`Hist.lemma_S`; `Hist.lemma_S_consec` for consecutive mates, where the hypotheses are the two K4s, the two moves, that g never moved and the K2 component entered); Lemma S′, Lemma X = X2, Lemma K; Proposition III with its binding step. (2) `lean/BK/HistorySanity.lean`: a three-move sequence in K9 satisfies every field and the hypotheses of Lemma S, so `Hist` is consistent. (3) Konigsberg `Areas/Coloring/Mozhan/History.lean`, `HistorySanity.lean`: CI green on `faaf0b3` (Lean 4.31.0, Mathlib, live axiom gate on the eight new registered theorems: the standard three axioms). One CI failure on the way (`5c61bc9`): the gate imports an entry's `Proofs` module, which did not import `History`; fixed by the import. (4) Not done: the remaining fields and the roughly twenty ledger cases of the K2 argument, appendices A, A′, B, D4 in history form; Proposition L9; Theorem T′; and that a counterexample has such a sequence at all (Lemma 4 under size-first, the rules).
- **2026-12-20: rule of evidence changed by the owner.** "*Proved* requires an independent human reading" is dropped. **From now on a complete Lean proof is a proof:** kernel-checked, no `sorry`, only `propext`, `Classical.choice`, `Quot.sound`, and the statement as the claim gives it, hypotheses included. This is level 3 of §0. Consequences: (1) `lemma6a-colouring`, `exchange-lemmas-lean`, `lean-witness-layer`, `lean-history-layer` are relabelled *proved* (each is the conditional statement it states). (2) K6 at Δ = 9 becomes *proved* when `K6Statement` has a Lean proof with no assumed structure: the fields of `Hist` must be derived for a counterexample (Lemma 4 under size-first, the rules), and Proposition L9, Theorem T′ and the K2 case analysis must be written in Lean. Until then the chain stays *argued*. (3) Earlier entries that say "kept at argued until a human reads it" describe the old rule and are left as history. (4) The one thing a Lean proof does not check is that the target statement says what is meant; `K6Statement` is ten lines and its Konigsberg form uses Mathlib's own `Colorable`, `maxDegree` and `CliqueFree`.
- **2026-12-20 (UTC, evening): Lean, the witness case of the K2 lemma is complete in the move sequence.** Asked again to finish the Lean proof. **Not finished; the list of what is left is now `lean/PROGRESS.md`.** Added (`lean-witness-case-k2`, *proved* under the new rule, as a conditional on the fields of `Hist`): (1) `Hist` gets four more fields: the start convention (`start`), `once`, `act_four` (the active component of a 3-part is a K4), `tri`; `deg2` now excludes the start vertex. The K9 model still satisfies all fields. (2) `lean/BK/Dynamics.lean`: **(D) derived**: `loc_const`, `loc_after`, `club_not_act`, `club_before` (arrival), `k4_of_send` (every K4 after time 0 is the last arrival plus a club), `club_step`, `club_absorb`, `club_persist`, `arrival`. (3) `lean/BK/Sender.lean`: `Hist.witness_structure` (the two K4s are {e, n, g, r} and {n, g, r, w} and the club is idle in between, derived by following the club: an arrival in between would make a K4 with no vertex allowed to move); **`Hist.witness_K6`, `Hist.witness_K6'`: Lemma S for every pattern with no structural hypothesis**; `Hist.sender_idle_or_once` (idle, which is Lemma S or X1, or active exactly once, which is X2). (4) Konigsberg: CI green on `777b93d` (Lean 4.31.0, Mathlib, live axiom gate on the nine new registered theorems: the standard three axioms). (5) Left for the K2 lemma: the pattern split, three more fields, about 24 extremal leaves, the appendices; then Proposition L9 and Theorem T′; and items A2 to A6 outside `Hist`.
- **2026-12-20 (UTC, later): top down. The skeleton of the Lean proof.** The owner asked for the main proof line first, with `sorry`, then filling in. (1) `lean/BK/Skeleton.lean` (`k6-lean-skeleton`, *partial*): **`k6_at_nine : K6Statement` is proved from five lemmas that are `sorry`**: `start`, `progress`, `no_exhaust_three`, `no_exhaust_edge`, `no_exhaust_path`. Proved in the file: `critical` (a counterexample gives a critical one, by going through the vertices), `supply` (case split on the active component), `step`, `runs` (induction), `too_long` (pigeonhole on `once`). New definitions: `CritCounter`, `Fresh`, `Hist.partAt`, `Hist.Optimal` (every partition of the sequence is a size-first minimum in the sense of `Exchange.lean`), `Rules` (**partial: S3F only**), `Run` (= `Hist` + `Optimal` + `Rules`), `Exhausted`. `sh lean/skeleton.sh` lists the remaining `sorry` (log: `lean/skeleton.log`). (2) `lean/PROOF.md`: the proof on one page, with the Lean names. (3) **A correction to the sketch given by voice:** this proof does not end with a stuck vertex and a clique of size 9 − 3 (that is Cranston–Rabern's ending); a vertex that has not moved can always move, so a run never stops, and the contradiction is with "each vertex moves at most once". (4) Known weakness of the skeleton: `Rules` lacks the K2 preference, canonical exit and rule C′, so `no_exhaust_path` is not provable as stated; `Run` carries the Lemma 4 facts as fields of `Hist`, so `start` and `progress` have to produce them. Compiles with the local Lean and in Konigsberg CI (`bk/scratch/Skeleton.lean`, Lean 4.31.0 with Mathlib, `a67708b`: "ok (with sorry)").
- **2026-12-20 (UTC, later): the skeleton, version 2.** The owner asked for the two weak spots to be fixed first and for the skeleton to be that of the Book proof, one Landon Rabern would approve. (1) **Lemma 4 is now its own lemma.** New bare objects in `lean/BK/Skeleton.lean`: `Reach` (reachability inside a part), `Seq` (positions and moves), `Seq.des` (the vertex left out), `Seq.act` (its component, a definition, not a field), `Seq.OptimalAt` (`Part.IsMin` of `Exchange.lean`), `Seq.FitsAt`, `Walk` (= `Seq` + the mover is active + optimal at every time + fits + start in a 3-part + `Rules`). A `Walk` carries no K4, cycle or degree fact. `structure_lemma : Walk → ∃ Hist, Agrees` is the only bridge to the decorated sequence. `partition` (was `start`) and `shuffle` (was `progress`) no longer carry Lemma 4. (2) **`Rules` is stated in full:** `s3f`; `fe` and `k2pref` (the order of targets in the bipartite part); `canon` (canonical exit, as "the mover is a neighbour of the latest entrant"); `cprime` (rule C′). (3) **Six `sorry`:** `partition`, `structure_lemma`, `shuffle`, `no_exhaust_three`, `no_exhaust_edge`, `no_exhaust_path`. Proved: `critical`, `supply`, `step`, `walks`, `too_long`, `k6_at_nine` from the six. (4) `lean/PROOF.md` rewritten: the seven steps, the four rules in words, and **a comparison with the shape of Rabern's own proofs**: same shape in five respects (extremal partition with a stated potential; one structure lemma; one move lemma; a counting contradiction; colouring facts apart from extremal facts); short of it in four (four rules where theirs has two conditions; three exhaustion lemmas where their Lemma 9 is one; a size-first potential that is not his; Δ = 9 only). Nobody can say what he would have approved; that is recorded there. (5) **Not checked:** that `Walk` is satisfiable with at least one move (optimality in K9 would have to be proved), and that the rules as stated are the ones the hand proof of Theorem T′ uses. Konigsberg copy (`bk/scratch/Skeleton.lean`, Lean 4.31.0 with Mathlib, `2b7f3fb`): "ok (with sorry)".
