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

## Two patches that weaken the hypotheses of the proof, and what follows (20 December 2026)

These do not add a file next to the proof; they change the proof's own text in a checked-out copy, by script,
and the proof is then rebuilt. Run in `proofs/k6-free` at commit `a55194f`, in this order:

    python3 holefree_patch.py .      # then copy HoleK6.lean to BK9/ and: lake build BK9.HoleK6
    python3 pen_patch.py .           # then copy HolePen.lean to BK9/ and: lake build BK9.HolePen

* `holefree_patch.py`: the proof uses `G.CliqueFree 6` in exactly three places, each time for a 6-clique that
  contains the hole of an optimal state. The script replaces the hypothesis by `HoleFree G` (no hole of an
  optimal state of an 8-critical set lies in a 6-clique): 38 binders, three uses, two small added lemmas, and
  the `_finite` corollary removed. `HoleK6.lean` then has
  **`exists_optimal_hole_in_K6`: if Δ ≤ 9 and G is not 8-colourable, some 8-critical set has an optimal state
  whose hole lies in a 6-clique**, and recovers the original theorem.
* `pen_patch.py`: the term −4|A| of the cost enters only through two identities for moves that keep |A| fixed.
  The script replaces it by an arbitrary function of |A| (a type class, so no call site changes).
  `HolePen.lean` then has **`exists_weighted_optimal_hole_in_K6`: for every `w : ℕ → ℤ` some state minimising
  2e(A) + 2e(R) + w(|A|) has its hole in a 6-clique.**

Checked on a GitHub runner (`brianrabern/konigsberg`, branch `check-cvlessis-k6`, commit `ceb9774`,
run 50694530915): their commit fetched by hash, Lean 4.37.0, Mathlib v4.37.0, both builds succeed, and

    'BK9.K6Free.exists_optimal_hole_in_K6' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BK9.K6Free.exists_weighted_optimal_hole_in_K6' depends on axioms: [propext, Classical.choice, Quot.sound]

The same two scripts, adapted, should apply to any proof of the same shape (a K7 proof by a (6,2) split, say):
replace "no K_t" by "no K_t through an optimal hole", rebuild, and read off the uses.
