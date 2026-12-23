# Additions to `proofs/k6-free` (github.com/cvlessis/bkdb, commit `a55194f`)

This folder contains additional Lean results built on [the K₆ proof by cvlessis](../k6-free/).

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

It is not compiled by `research/club-k6-lean/check.sh` of this repository, which has no Mathlib.

## Two patches that weaken the hypotheses of the proof, and what follows (20 December 2026)

These do not add a file next to the proof; they change the proof's own text in a checked-out copy, by script,
and the proof is then rebuilt. Run in a **copy** of `proofs/k6-free` (commit `a55194f`; do not patch the
committed folder), in this order:

    python3 holefree_patch.py .      # then copy HoleK6.lean to BK9/ and: lake build BK9.HoleK6
    python3 pen_patch.py .           # then copy HolePen.lean to BK9/ and: lake build BK9.HolePen

* `holefree_patch.py`: the proof uses `G.CliqueFree 6` in exactly three places, each time for a 6-clique that
  contains the hole of an optimal state. The script replaces the hypothesis by `HoleFree G` (no hole of an
  optimal state of an 8-critical set lies in a 6-clique): 38 binders, three uses, two small added lemmas, and
  the `_finite` corollary removed. `HoleK6.lean` then has
  **`exists_optimal_hole_in_K6`: if Δ ≤ 9 and G is not 8-colourable, some 8-critical set has an optimal state
  (h, A, R) whose hole lies in a 6-clique Q, in one of three ways (`HoleCfg`): h has exactly five neighbours
  in A; or Q ⊆ A + h; or Q is h, its neighbours in R, and two more vertices**. It recovers the original theorem.
* `pen_patch.py`: the term −4|A| of the cost enters only through two identities for moves that keep |A| fixed.
  The script replaces it by an arbitrary function of |A| (a type class, so no call site changes).
  `HolePen.lean` then has **`exists_weighted_optimal_hole_in_K6`: for every `w : ℕ → ℤ` some state minimising
  2e(A) + 2e(R) + w(|A|) has its hole in a 6-clique.**

Checked on a GitHub runner (`brianrabern/konigsberg`, branch `check-cvlessis-k6`, commit `b700c7f`,
run 50697899405; first versions: `ceb9774`, run 50694530915): their commit fetched by hash, Lean 4.37.0, Mathlib v4.37.0, both builds succeed, and

    'BK9.K6Free.exists_optimal_hole_in_K6' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BK9.K6Free.exists_weighted_optimal_hole_in_K6' depends on axioms: [propext, Classical.choice, Quot.sound]

The same two scripts, adapted, should apply to any proof of the same shape (a K7 proof by a (6,2) split, say):
replace "no K_t" by "no K_t through an optimal hole", rebuild, and read off the uses.

## `Split.lean`: the first step for any split, and for 6 + 2 (20 December 2026)

Ours; imports `BK9.Partition` of the unpatched proof and uses only its general lemmas. Copy to `BK9/Split.lean`,
then `lake build BK9.Split`. Namespace `BK9.Split`; a state for the split a + r = 8 is `Feas G a r U h A R`,
an optimal one `Opt G a r U h A R` (least number of edges inside the two sides).

* `Opt.hole_left` (any split, a ≥ 3): the hole lies in a clique on a + 1 vertices inside A + h, or it has at
  least a + 1 neighbours in A.
* `k7_or_seven_two`: **if Δ ≤ 9 and G is not 8-colourable, then G contains a K7, or some 8-critical set has an
  optimal (6,2) state whose hole has degree 9, seven neighbours in A and two in R.**
* In a graph with no K7: `Opt.six_two` (hole of type (7,2)); `Opt.six_two_removable`, `Opt.six_two_of_high`
  (a vertex that can be made the hole inside A + h has six or seven neighbours there, and with seven it is the
  hole of an optimal state); `Opt.six_two_right` (every vertex that can be made the hole on the bipartite side
  is again a hole of type (7,2), at an optimal state).
* With no assumption on cliques: `Opt.cross_le`, `Opt.six_two_degIn_J_le` (every vertex of A + h has at most
  seven neighbours in A + h), `Opt.six_two_exists_crit` (**A + h contains a 7-critical set through the hole
  in which every vertex has six or seven neighbours**).

* Added later the same day: `tight_cycle`, `Opt.six_two_cycle` (**in a graph with no K7 the hole lies on an
  odd cycle inside R + h that is a component of G[R + h], and every vertex of the cycle is the hole of an
  optimal state with the same A, with seven neighbours in A**); `Opt.swap_le`, `Opt.six_two_exchange` (for
  v in A with seven neighbours in A and two in R, and u one of the two: A − v + u is not 6-colourable, or u
  has at least seven more neighbours in A than in R); `k7_or_exact_triangle` (**with Rabern's theorem at
  seven colours as a hypothesis, `RabernSeven`: G contains a K7, or every optimal (6,2) state has three
  pairwise adjacent vertices of A + h with exactly seven neighbours in A + h**).

Run 50700961504 (commit `bd95997`; first: 50700474449, `66a7e51`): build succeeds,
and for `hole_left`, `six_two_removable`, `six_two_of_high`, `k7_or_seven_two`, `six_two_right`,
`six_two_degIn_J_le`, `six_two_exists_crit`, `six_two_cycle`, `swap_le`, `six_two_exchange`,
`k7_or_exact_triangle` the axioms are `[propext, Classical.choice, Quot.sound]`. `RabernSeven` is a
hypothesis of the last theorem, not an axiom and not proved.

## Rabern's theorem at seven colours (`Split.lean`, added 20 December, night)

`Split.lean` now ends with a complete proof of `rabernSeven`: a 7-critical set with all degrees at most seven
and no three pairwise adjacent vertices of degree seven is a `K₇` (Rabern, arXiv 1202.5855, case χ = 7;
proof after Kostochka, Rabern and Stiebitz). It uses only the general lemmas of `proofs/k6-free`
(`BK9/Brooks.lean`, `BK9/Partition.lean`). Main steps: `exists_low_double_k4`, `exists_low_joined`
(the walk: `Trail`, `trail_step`), `seven_clique_or_gap`, `merge`, `gap_pair`, `gap_count`.
With it, `k7_or_exact_triangle'` has no hypothesis. Checked on Konigsberg branch `check-cvlessis-k6`,
commit `5ed1d31`, run 50706628665: build succeeds, axioms `propext`, `Classical.choice`, `Quot.sound`.
To check it yourself: copy `Split.lean` into a copy of `proofs/k6-free/BK9/` and run `lake build BK9.Split`.

`Split.lean` continues (20 December, night): `rabernSeven_removable` and `k7_or_movable_triangle` (the same
theorem for a set that is only not 6-colourable with a removable vertex; `docs/TOWARD_BK9.md` §19), and the
section `General`: `rabern_removable`, `rabern_critical`, `bk_odd_or_high_clique` for every `tt ≥ 3`, and
`k9_or_high_k4` (Δ ≤ 9 and not 8-colourable ⇒ K9 or four pairwise adjacent vertices of degree nine;
`docs/TOWARD_BK9.md` §21). Checked on Konigsberg branch `check-cvlessis-k6`, commit `02fa7b6`, run 50734129377:
build succeeds, axioms `propext`, `Classical.choice`, `Quot.sound`.
