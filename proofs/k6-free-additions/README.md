# Additions to `proofs/k6-free` (github.com/cvlessis/bkdb, commit `a55194f`)

`proofs/k6-free` is not in this repository and is not ours. This folder holds Lean that is built on top of it.

* `Cross.lean` — moves of a vertex across the two sides of a (5,3) state. Copy it to `BK9/Cross.lean` in
  `proofs/k6-free`; it imports `BK9.Partition` only. Then `lake build BK9.Cross`.
* What it proves and what it is for: `docs/FOR_K6_FREE.md` §§1–2.

Checked on a GitHub runner (repository `brianrabern/konigsberg`, branch `check-cvlessis-k6`, run 50675320174):
their commit fetched by hash, Lean 4.37.0, Mathlib v4.37.0, `Build completed successfully (6726 jobs)`, no
warnings from this file, and

    'BK9.K6Free.Optimal.degIn_J_le_six' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BK9.K6Free.Optimal.degIn_R_of_six' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BK9.K6Free.Optimal.exists_crit_five_six' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BK9.K6Free.Optimal.not_colOn_cross_of_six' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BK9.K6Free.Optimal.swap_le' depends on axioms: [propext, Classical.choice, Quot.sound]

It is not compiled by `lean/check.sh` of this repository, which has no Mathlib.
