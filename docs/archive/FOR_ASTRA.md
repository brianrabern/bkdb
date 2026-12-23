# Brief for an outside prover (written 20 December 2026)

This file is a self-contained task description for a model or person who has not seen this project. Everything
it refers to is in this repository. Output is accepted only as Lean that builds as described in §4.

## 1. The goal

**Target theorem (open).** For a finite simple graph G:

```lean
theorem k7_at_nine {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 7) : G.Colorable 8
```

In words: maximum degree at most 9 and no K7 implies 8-colourable. This is a weakening of the
Borodin–Kostochka conjecture at Δ = 9 (which has "no K9"). With "no K6" it is proved (`proofs/k6-free`,
theorem `BK9.K6Free.colorable_of_cliqueFree_six`).

## 2. What is already proved in Lean (use it)

Folder `proofs/k6-free` (not ours; general lemmas in `BK9/Brooks.lean`, `BK9/Partition.lean`) and our file
`proofs/k6-free-additions/Split.lean` (namespace `BK9.Split`). Vocabulary:

- `ColOn G S k`: the set S is k-colourable. `Crit G k S`: S is not k-colourable, every S − v is.
- `degIn G S v`: number of neighbours of v in S.
- `Opt G 6 2 U h A R`: U − h is split into a 6-colourable A and a 2-colourable R with the fewest edges inside
  the two sides ("optimal (6,2) state with hole h").

Theorems (all in `Split.lean`):

- `rabernSeven`: if `Crit G 6 F`, every vertex of F has at most seven neighbours in F and no three pairwise
  adjacent vertices of F have seven, then F is a 7-clique.
- `k7_or_exact_triangle'`: if Δ ≤ 9 and G is not 8-colourable, then G has a K7 or some 8-critical U has, at
  every optimal (6,2) state, three pairwise adjacent vertices of A + h with exactly seven neighbours in A + h.
- In a K7-free graph, at an optimal (6,2) state: the hole has seven neighbours in A and two in R
  (`Opt.six_two`); it lies on an odd cycle that is a component of G[R + h], every vertex of which is the hole
  of an optimal state with the same A (`Opt.six_two_cycle`, `Opt.six_two_cycle_room`); every vertex of A + h
  has at most seven neighbours in A + h (`Opt.six_two_degIn_J_le`); a vertex v of A + h with (A + h) − v
  6-colourable and seven neighbours there is the hole of an optimal state (`Opt.six_two_removable`); a vertex of
  A with seven neighbours in A has exactly two neighbours in R, each with at least seven neighbours in A
  (`Opt.six_two_heavy`); exchange inequalities (`Opt.cross_le`, `Opt.swap_le`, `Opt.six_two_exchange`).

So the target follows from: **in a K7-free graph with Δ ≤ 9 and an 8-critical U, some optimal (6,2) state has
no three pairwise adjacent vertices with exactly seven neighbours in A + h.** Sharper, since 20 December (late
evening), by `k7_or_movable_triangle`: it is enough to exclude three such vertices *each of which can be removed
leaving A + h 6-colourable* (each is then the hole of an optimal state).

## 3. Sub-targets, in order of preference

Notes: `docs/TOWARD_BK9.md` §§14–17. Call a vertex of J = A + h *exact* if it has seven neighbours in J, and
*movable* if J minus it is 6-colourable.

1. **The target theorem of §1**, by any route.
2. **(O1)** Moves: exchange a movable exact vertex with a vertex of its odd cycle. Fix one optimal state
   (J₀, R₀) and take a state (J, R) reachable by moves with |J ∩ R₀| largest. Show every exact vertex of J lies
   in R₀. Since R₀ is 2-colourable this gives no triangle of exact vertices, hence the target. Known difficulty:
   a movable exact vertex outside R₀ has its whole cycle outside R₀.
3. **Done on 20 December (late evening): the candidate statement below is proved** (`rabernSeven_removable`), and
   `k7_or_movable_triangle` gives the obstruction as a triangle of movable exact vertices only. Skip this item;
   the open target is item 2. Earlier text, kept for the record: **(O2), superseded on 20 December (evening):** `k7_or_movable` in `Split.lean` now gives the obstruction as one of
   two shapes made of movable vertices (`docs/TOWARD_BK9.md` §18); the target is to exclude both shapes at one
   optimal state. The abstract question below is kept only as a side question.
   Exact vertices that are not movable cannot be exchanged. Wanted: a form of `rabernSeven` that only
   constrains movable vertices. Candidate statement, **truth not known**:

   ```lean
   theorem rabernSeven_removable (J : Finset V) (hJ : ¬ ColOn G J 6)
       (hrem : ∃ v ∈ J, ColOn G (J.erase v) 6)
       (hΔ : ∀ v ∈ J, degIn G J v ≤ 7)
       (hT : ∀ x ∈ J, ∀ y ∈ J, ∀ z ∈ J, G.Adj x y → G.Adj y z → G.Adj x z →
         ColOn G (J.erase x) 6 → ColOn G (J.erase y) 6 → ColOn G (J.erase z) 6 →
         degIn G J x = 7 → degIn G J y = 7 → degIn G J z = 7 → False) :
       ∃ Q ⊆ J, G.IsNClique 7 Q
   ```

   Without `hrem` it is false (two disjoint copies of a K7-free 7-critical graph of maximum degree 7). The
   model for a proof is the five-colour lemma of `proofs/k6-free` (`six-cliques.tex`, Lemma "Five colours",
   proved there with hypergraphs). **A counterexample is as useful as a proof**: give the graph as an explicit
   edge list.
4. **The clique bundle** (`docs/TOWARD_BK9.md` §20(a)): prove it cannot occur in a K7-free graph with Δ ≤ 9, or exhibit
   a K7-free graph A₀ ∪ Q, Q a K5 whose vertices have five neighbours in A₀ each, A₀ 6-colourable, A₀ plus any
   two vertices of Q 6-colourable, A₀ plus any three not, every vertex of A₀ plus three of Q with at most seven
   neighbours there. Give it as an edge list.
5. **A finite local model.** A graph with Δ ≤ 9 and no K7 together with a family of (6,2) states closed under
   the moves, satisfying every lemma of §2, in which every state has a triangle of exact vertices. It need not
   be 9-chromatic. It shows which further constraint a proof must use.

## 4. How output is checked

- Lean toolchain: the file `proofs/k6-free/lean-toolchain`; Mathlib at the revision in
  `proofs/k6-free/lake-manifest.json` (tag v4.37.0).
- Work on a **copy** of `proofs/k6-free`. Copy `proofs/k6-free-additions/Split.lean` to `BK9/Split.lean` in the
  copy. Put new work in a new file `BK9/K7.lean` with `import BK9.Split`. Then
  `lake exe cache get && lake build BK9.K7`.
- Accepted: no `sorry`, no new `axiom`, no `native_decide`; `#print axioms` of each main theorem shows only
  `propext`, `Classical.choice`, `Quot.sound`. The statement must be the one asked for, unchanged.
- Do not edit the files of `proofs/k6-free`. Do not push to `main`: send a branch, a pull request or the file.
- Prose arguments are welcome as notes but count as *argued*, not *proved*.

## 5. What not to spend time on

- Clique size Δ − 3 for Δ = 10, 11, 12 by the method of `proofs/k6-free` (its persistence step is specific to
  the split 5 + 3; `docs/TOWARD_BK9.md` §17(a)).
- Restricting the hole to a prescribed set (`docs/TOWARD_BK9.md` §13: it does not localise).

## Added 20 December (night): what is known about item 4 (the clique bundle)

`docs/TOWARD_BK9.md` §21(b),(c). A bundle needs at least ten vertices in A₀; at ten, every A₀ + T is 7-critical
on 13 vertices and each vertex of A₀ is adjacent to 0, 1, 4 or 5 of the q's. In every 6-colouring of A₀ the
lists of missing colours are of one of three types. Five equal outside neighbourhoods are impossible. A solver
search finds no bundle with ten outside vertices (`research/scripts/bundle_n10_patterns.py`); eleven and more are open. Also new in `Split.lean`:
`rabern_removable` and `rabern_critical` for every `tt ≥ 3`, usable at other splits.
