# A complete Lean proof of K6 at Δ = 9 by another route (checked 20 December 2026)

**Source.** `github.com/cvlessis/bkdb`, folder `proofs/k6-free`, commit
`a55194fa06f1c2565f0b5aa75189381d5938d78d` (author "Cheeto Fingers"; author date 19 December 2026,
commit date 20 December 2026). This repository now includes the author's [original proof package](../proofs/k6-free/) unchanged.

**Statement** (`BK9.lean`, Mathlib's own vocabulary):

    theorem BK9.K6Free.colorable_of_cliqueFree_six {V : Type*} [DecidableEq V] [Fintype V]
        {G : SimpleGraph V} [DecidableRel G.Adj]
        (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) : G.Colorable 8

That is K6 at Δ = 9: a graph with maximum degree at most 9 and no 8-colouring has a K6.

**What was checked here, and how.**

| Check | Result |
| --- | --- |
| Sources read for ways around the kernel (`sorry`, `axiom`, `native_decide`, `unsafe`, `extern`, `#eval`, `elab`, `initialize`, `IO`, imports of `Lean`) | none; three tactic macros and local notations only; imports are Mathlib and the project's own files |
| Mathlib revision in the manifest | `b19a33db…`, which is the tag `v4.37.0` of `leanprover-community/mathlib4` (checked with `git ls-remote`) |
| Build, Lean 4.37.0 with that Mathlib, on a GitHub runner | `Build completed successfully (6759 jobs)` |
| `#print axioms` of the two public theorems and three inner ones | `propext`, `Classical.choice`, `Quot.sound` only |
| Our own restatement, written here, proved from theirs in one line (`¬ Colorable 8 → ¬ CliqueFree 6` under `∀ v, G.degree v ≤ 9`) | compiles; same three axioms |
| Their `verify.sh`: replay of the exported proof terms by `leanchecker`, `lean4lean`, `nanoda` | "All three proof replays passed" |

The run: Konigsberg, branch `check-cvlessis-k6`, workflow `check external K6 proof`, run 50669113540
(read-only permissions, no secrets, the commit fetched by its hash).

**Not checked.** The 11 000 lines of proof and the manuscript (`six-cliques.tex`) were not read through.
By the rule of this repository that is not needed for the word *proved*: the statement was read and the
kernel checked the rest. Priority and novelty are separate questions (`docs/LITERATURE.md` found no K6 at
Δ = 9 in the literature as of this date).

**The method, from the manuscript's first two sections (read; the rest skimmed).** Split the graph minus one
vertex into a 5-colourable part A and a 3-colourable part R (8 = 5 + 3), minimising e(A) + e(R) − 2|A|.
A hole with exactly 5 neighbours in A would sit in a K6 by Brooks' theorem, so the hole has 6 neighbours in A
and 3 in R. Then A plus the hole is a graph with no 5-colouring whose removable vertices have degree at most 6
and whose removable vertices of degree 6 induce a matching; a lemma, proved by induction with hyperedges
allowed, says such a graph contains a K6.

**Relation to the club argument of this repository.** Independent. Theirs uses parts (5, 3) and no move
sequence; ours uses parts (3, 3, 2) and a walk. Ours is not complete in Lean (`research/club-k6-lean/PROGRESS.md`).
