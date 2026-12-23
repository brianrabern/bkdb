# Additions on top of `proofs/k7-minimum`

`Eight.lean` (namespace `BK9.Reverse.Eight`, 3056 lines, no `sorry`) builds on the minimum-order package
(`BK9.Reverse.Minimum`, `BK9.ChildMinimal.colOn_of_le`) and on `proofs/k6-free-additions/Hall.lean`.
`proofs/k7-minimum` itself is not edited.

For a counterexample to Borodin–Kostochka at Δ = 9 with the fewest vertices:

| Theorem | Statement |
|---|---|
| `add_edge` | Two vertices of a set R, each with a neighbour outside R: either R has an 8-colouring separating them, or they are joined to a common 7-clique inside R. |
| `no_three_over_seven` | No three vertices are joined to the same 7-clique. |
| `no_two_over_seven` | No two vertices are joined to the same 7-clique. |
| `not_seven_of_eight` | No vertex outside an 8-clique is adjacent to seven of its vertices. |
| `le_three_of_eight` | A vertex outside an 8-clique is adjacent to at most three of its vertices. |
| `eight_cliques_inter` | Two different 8-cliques share at most three vertices. |
| `nine_two` | No nine vertices form a clique minus one or two edges (so every nine vertices miss at least three edges). `two_pairs` is the case of two disjoint missing edges (K₅ ∨ C₄). |
| `le_one_of_eight` | **A vertex outside an 8-clique is adjacent to at most one of its vertices.** |
| `eight_cliques_disjoint` | Two different 8-cliques are disjoint. |
| `low_unique` | At most one vertex of an 8-clique has exactly one neighbour outside it. |
| `nine_split` | No nine vertices consist of a 7-clique Z and two adjacent vertices x, w, each missing at most two vertices of Z, with x missing y and w missing a different y'. |
| `two_stars` | G minus an 8-clique Q stays 8-colourable when x is joined to the outside neighbours of some q₁ ∈ Q and p to those of some q₂ ∈ Q, if x and p have at least as many neighbours in Q as they gain. |
| `add_low_edge`, `exists_low_clique` | Adding an edge between two non-adjacent vertices of degree ≤ 8 gives another minimum-order counterexample; so one exists in which the vertices of degree ≤ 8 are pairwise adjacent. |
| `low_card_le_seven`, `exists_nearly_regular` | In that normal form at most seven vertices have degree ≤ 8; every vertex has degree ≥ 8 (`eight_le_degree`). |
| `minimum_of_le` | A spanning subgraph that is not 8-colourable is again a minimum-order counterexample. |
| `clique_meets_eight`, `seven_inside_or_disjoint` | A clique meeting an 8-clique Q and not inside it has at most three vertices; a 7-clique is inside Q or disjoint from it. |
| `exterior_seven_or_colorable` | For two disjoint edges of Q: a 7-clique disjoint from Q exists, or G without the two edges is 8-colourable. |
| `two_low` , `two_low_same` | Two vertices of an 8-clique with exactly one outside neighbour each have the same outside neighbour. |

`add_edge`, `no_two_over_seven` and `le_one_of_eight` are Lemmas 2.3 and 2.5 and Corollary 2.11 (at k = 9) of Cranston and Rabern, *Coloring a graph
with Δ − 1 colors: conjectures equivalent to the Borodin–Kostochka conjecture that appear weaker*; the proofs
here were written for this file (edges are added, nothing is contracted).

## `Named.lean`: what a stronger induction hypothesis gives (conditional)

Namespace `BK9.Reverse.Named`, imports `Seven.Eight`. `NamedBelow n` (the named-colours statement below order
n; `docs/TOWARD_BK9.md` §29) and `MatchedBelow n` are hypotheses, not theorems.

| Theorem | Statement |
| --- | --- |
| `absorb_eight` | Under `NamedBelow (card V)`: a graph with Δ ≤ 9, no K9 and an 8-clique Q in which every outside vertex has at most one neighbour and no vertex of Q has two adjacent outside neighbours is 8-colourable. |
| `adjacent_contacts` | Under `NamedBelow (card V)`: every 8-clique of a minimum-order counterexample has a vertex whose two outside neighbours are adjacent. |
| `no_eight_of_matched` | Under `MatchedBelow (card V)`: a minimum-order counterexample has no 8-clique. |
| `statement_of_named`, `named_of_matched` | The hypothesis for all n gives the conjecture at Δ = 9; the matched variant implies the named one. |

Checked on Konigsberg branch `check-cvlessis-k6`, commit `13b882b`, run 50920860160 (copy to
`Seven/Named.lean`, `lake build Seven.Named`): 7 theorems audited, axioms `propext`, `Classical.choice`,
`Quot.sound`.

## `NamedBrooks.lean` and `NamedFive.lean`: unconditional results on named colours

Namespace `BK9.NamedBrooks`. `NamedBrooks.lean` imports `BK9`; `NamedFive.lean` imports it.

| Theorem | Statement |
| --- | --- |
| `named_brooks` | A connected set is colourable from lists "palette P (at least three colours), or P minus one colour; adjacent removed colours different; each list at least the degree", unless it is a clique on \|P\| + 1 vertices with no colour removed. |
| `listCol_or_full` | The general form: lists inside P, of size at least 2 and at least the degree, with L v ⊄ L u whenever u, v are adjacent and L u ≠ P. Then colourable, or all lists are P. |
| `listCol_named` | The same lists on any set (not necessarily connected) with no clique on \|P\| + 1 vertices: colourable. |
| `named_of_cliqueFree_five` | **Maximum degree ≤ 9, no 5-clique, c a proper partial 8-colouring of vertices of degree ≤ 8 ⇒ a proper 8-colouring that differs from c on its domain.** |

Checked on Konigsberg branch `check-cvlessis-k6`, commit `3561774`, run 50927959707 (copy to `Seven/`,
`lake build Seven.NamedFive`): 5 theorems audited, axioms `propext`, `Classical.choice`, `Quot.sound`.

## `NamedExterior.lean`: a 5-clique outside an 8-clique

`BK9.Reverse.Named.exterior_five`: maximum degree ≤ 9, not 8-colourable, Q an 8-clique whose outside vertices
have at most one neighbour in Q and whose vertices have no two adjacent outside neighbours ⇒ a 5-clique
disjoint from Q. No minimality. Checked at Konigsberg `cacd121`, run 50930716486 (2 theorems audited).

## `Outside.lean`: the outside of an 8-clique is not 6-colourable

`BK9.Reverse.Eight.outside_not_six`: G a minimum-order counterexample, Q an 8-clique, γ : V → Fin 6. Then two
adjacent vertices outside Q have the same colour under γ. Stronger, `outside_minus_two_not_six`: there are two
non-adjacent outside vertices x₀, x₁ such that the same holds after removing them. `exists_far_contacts`: two
vertices of Q have non-adjacent outside neighbours. `not_six_of_two_contacts` is the statement without
minimality (hypotheses: 8 vertices with at most two outside neighbours each, no outside vertex with two
neighbours among them, not 8-colourable). `not_six_of_shared_contact` is the analogue for a 7-set: an outside
vertex x with at least two neighbours and two non-neighbours in it, and G − Q − x is not 6-colourable (section 40
of `docs/TOWARD_BK9.md`). 487 lines; imports `Seven.Eight` only. Checked at Konigsberg `a511a2f`, run
51118412724 (7 theorems audited, axioms `propext`, `Classical.choice`, `Quot.sound`).

Added 22 December: `not_seven_of_full_mark` and `outside_minus_mark_not_seven`: for an independent set Z outside
Q containing every outside neighbour of some q₀ ∈ Q and an outside neighbour of a second vertex of Q, and no
neighbour of a third, G − Q − Z is not 7-colourable. Checked at Konigsberg `958a1ef`, run 51132171483 (9
theorems audited, same axioms).

## `Skeleton.lean`: the proof skeleton as one theorem

`BK9.Reverse.Eight.statement_iff_goals : Statement ↔ GoalA ∧ GoalB`. `GoalA`: a minimum-order counterexample
with an 8-clique has an 8-clique Q and a colouring of the outside with no colour seen by all of Q and no seven
vertices of Q seeing exactly the same two colours. `GoalB`: one without 8-clique has a 7-clique Q and a
colouring of the outside with no two colours each seen by all of Q and no six vertices of Q seeing exactly the
same three colours. Also `statement_of_goals`, `excludes_eight_of_goalA`, `excludes_seven_of_goalB`,
`goalB_of_forall`, `colorable_of_goodEight`, `colorable_of_goodSeven`, `out_card_le_seven`. 131 lines. Checked
at Konigsberg `25cb255`, run 51127519832 (5 theorems audited, axioms `propext`, `Classical.choice`,
`Quot.sound`). The English version is `docs/archive/PROOF_SKELETON.md`.

Added 22 December, the spread criterion: `goodEight_of_spread` (every colour seen by at most 6 vertices of Q
implies `GoodEight`), `goodSeven_of_spread` (at most 5, `GoodSeven`), `goalA_of_spread`, `goalB_of_spread`.
Checked at Konigsberg `26d0ea5`, run 51134297482 (9 theorems audited, same axioms).

To check: copy `proofs/k7-minimum` somewhere, copy `../k6-free-additions/Hall.lean` to `Seven/Hall.lean` and
`Eight.lean` to `Seven/Eight.lean`, then `lake exe cache get && lake build Seven.Eight`. Checked on Konigsberg
branch `check-cvlessis-k6`, commit `b5af31d`, run 50903383497: build succeeds, axioms `propext`,
`Classical.choice`, `Quot.sound`.

## `TwoSides.lean`: the frame of route 2

`colorable_eight_of_split` (two 4-colourable sides give an 8-colouring), `exists_bad_side` (in a minimum-order
counterexample every division has a side that is not 4-colourable), `GoalSplit`, `statement_of_split`, and
`statement_iff_split : Statement ↔ GoalSplit`. 83 lines; imports `Seven.Skeleton`. This is line 4 of
`docs/archive/PROOF_SKELETON_SPLIT.md`. Checked at Konigsberg `5253546`, run 51156977986 (4 theorems audited, axioms
`propext`, `Classical.choice`, `Quot.sound`), then renamed from `Split.lean` at `7c24115` without change.

## `Cut.lean`: least divisions, the own-degree bound and the clique lemma

Mathlib only (`import Mathlib`), namespace `BK9.Cut`; it does not use the rest of the package. For a division
`s : V → Bool` with budgets `r : Bool → ℕ`: `cost_swap` (the exact change of the cost when one vertex changes
sides), `own_le` (in a least division with budgets summing to 8 and degrees at most 9, every vertex has at
most `r (s u)` neighbours on its own side), `cross_degree` (two adjacent vertices on different sides with full
own sides have degree 9) and `cross_adj` (the clique lemma: two neighbours across of a vertex with a full own
side, themselves with full own sides, are adjacent). These are S2 and S4 of `docs/archive/PROOF_SKELETON_SPLIT.md`
and hold for 4 + 4 and for 7 + 1 colours alike (`docs/TOWARD_BK9.md` §47(c), §48(a)).

To check: in a copy of `proofs/k7-minimum` (for its toolchain and Mathlib version), `lake exe cache get` and
`lake env lean Cut.lean`. Checked at Konigsberg `865c394`, workflow "check Cut.lean", run 51176129589
(4 theorems audited, axioms `propext`, `Classical.choice`, `Quot.sound`).
