# Additions on top of `proofs/k7-minimum`

`Eight.lean` (namespace `BK9.Reverse.Eight`, 1815 lines, no `sorry`) builds on the minimum-order package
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
| `two_low` , `two_low_same` | Two vertices of an 8-clique with exactly one outside neighbour each have the same outside neighbour. |

`add_edge` and `no_two_over_seven` are Lemmas 2.3 and 2.5 (at k = 9) of Cranston and Rabern, *Coloring a graph
with Δ − 1 colors: conjectures equivalent to the Borodin–Kostochka conjecture that appear weaker*; the proofs
here were written for this file (edges are added, nothing is contracted).

To check: copy `proofs/k7-minimum` somewhere, copy `../k6-free-additions/Hall.lean` to `Seven/Hall.lean` and
`Eight.lean` to `Seven/Eight.lean`, then `lake exe cache get && lake build Seven.Eight`. Checked on Konigsberg
branch `check-cvlessis-k6`, commit `8b05ce1`, run 50862818707: build succeeds, axioms `propext`,
`Classical.choice`, `Quot.sound`.
