# Lean: the club argument for K₆ (archived, unfinished)

> **Archived.** This is an unfinished attempt from 20 December 2026, moved here from `lean/` at the top of
> the repository. It is not the proof. K₆ at degree nine is proved in [`proofs/k6-free`](../../proofs/k6-free/README.md)
> and the Borodin–Kostochka conjecture in [`proofs/bk9-core`](../../proofs/bk9-core/README.md).
> The text below is as it was written.

**Status on 20 December 2026: the ten files in `BK/` compile with no error and no `sorry`** (`check.log`).
**The theorem χ = Δ = 9 ⇒ K6 is not proved in Lean.** What is checked is listed below; what is missing is listed after it.

**The proof on one page: `research/club-k6-lean/PROOF.md`. The skeleton: `research/club-k6-lean/BK/Skeleton.lean` (contains `sorry`; `sh research/club-k6-lean/skeleton.sh`
lists what is left; not part of `check.sh`). Progress list: `research/club-k6-lean/PROGRESS.md`.**

**Rule (owner, 20 December 2026): a complete Lean proof is a proof; no human reading is required.** For K6 at Δ = 9
that means: `K6Statement` (or its Mathlib form in Konigsberg) proved with no `sorry`, only the three standard
axioms, and no hypothesis standing in for an unproved part. `Hist` with assumed fields, or views taken as given,
are such hypotheses, so the theorems of `Witness.lean` and `History.lean` are proved as conditional statements
and the target is not reached until the fields are derived for a counterexample.
Checker: Lean 4, core only (no Mathlib), built here from the source of `leanprover/lean4` at tag v4.37.1; the binary
that checked them is that tree's bootstrap compiler ("stage0", reports version 4.37.0-pre) with the `Init` library
it compiled. The same proofs compile with the official Lean 4.31.0 toolchain as the Konigsberg entry
`Literature/Coloring/CranstonRabern_PartitionColoringLemmas` (that repository's CI on commit `b80874e`, 20 December
2026 UTC: build and live axiom gate green). These files themselves have not been run through an official binary; to do so:

    sh research/club-k6-lean/check.sh                 # any recent Lean 4 on PATH; core only, no lake project needed

Axioms used by the theorems: `propext`, `Classical.choice`, `Quot.sound` (the standard three).

## What is checked

| File | Theorem | Statement |
| --- | --- | --- |
| `BK/Lemma6a.lean` | `BK.extend_colouring` | a proper colouring of a vertex set P extends to P + u when u is not adjacent to x3, {x1, x2, x3} is a triangle and a whole component of P, and u has at most two neighbours in P outside it |
| | `BK.assemble` | proper colourings of three sets that cover V, with disjoint colour sets, glue to a proper colouring of the graph |
| | `BK.lemma_6a` | **Lemma 6(a)**: with those hypotheses for the part P0 of a partition of G − u, if G has no proper colouring with the colours C0 ⊕ C1 ⊕ C2 then u is adjacent to x3 |
| `BK/Static.lean` | `BK.extend_two_blocks` | component form of Lemma 5(a), contrapositive: if P splits into two blocks with no edge between them and u has at most two neighbours in each, P + u has a proper colouring (three colours exist) |
| | `BK.extend_le_two`, `BK.extend_le_one` | a vertex with at most 2 (at most 1) neighbours in P can be added, with 3 (2) colours: the degree bounds 3, 3, 2 of the uncoloured vertex |
| `BK/Exchange.lean` | `BK.exch0_isMin`, `exch1_isMin`, `exchb_isMin` | **uses minimality.** Exchanging the uncoloured vertex u with a vertex x of a part keeps a size-first minimum partition, when the neighbours of u in the part are matched injectively with neighbours of x and the new part is colourable |
| | `BK.virtual_move0`, `virtual_move1`, `triangle_exch_b` | the virtual move of the history engine (u has exactly three neighbours x1, x2, x3 in a 3-part, x1 ~ x2, x1 ~ x3), and the same for a triangle in the bipartite part |
| | `BK.no_lower0`, `no_lower1`, `no_lowerb` | no exchange lowers the number of edges inside parts (finiteness as `DFin`) |
| | `BK.nbr_le_two_0`, `nbr_le_two_1`, `nbr_le_one_b` | a neighbour of u in a 3-part where u has at most three neighbours has at most two neighbours in that part (bipartite part: two, one): the first step of Lemma 4(1) |
| | `BK.pb_nbrs_two_0`, `pb_nbrs_two_1` | every vertex of a 3-part has two neighbours in the bipartite part |
| `BK/Witness.lean` | `BK.View.join` | **(J)** of `docs/archive/K2_HAND.md`: a view (one uncoloured vertex, three properly coloured sets) with at most four neighbours in a 3-part, two of them in a K3 that is a whole component, is adjacent to the third |
| | `BK.View.pair`, `View.pair_of_adj` | **(P), Pairing**: a view whose neighbours in the bipartite part are among e, y, where {e, v} is a whole component of that part, is adjacent to v |
| | `BK.View.six_Sb`, `View.six_Sb'` | **6-S(b)**, both colouring steps; the degree count of the note is a hypothesis (a disjunction) |
| | `BK.lemma_S` | **Lemma S, the witness lemma**, snapshot form: static adjacencies of the two K4s and the entry, four views (g at m2; v between; v and e after the entry) ⇒ {e, v, n, g, r, w} is a K6 |
| | `BK.lemma_S'`, `lemma_K`, `lemma_X`, `lemma_D4` | Lemma S′; Lemma K (also Proposition III and §2 (i), (iii) j = 2); Lemma X = Lemma X2 (also §3a); the K6 behind D4: same form |
| | `BK.Graph.hasClique_of_isK6` | six pairwise adjacent vertices are a clique of size 6 in the sense of `K6Statement.lean` |
| `BK/History.lean` | `BK.Hist` | **a move sequence as a structure**: parts and active component at each time, one vertex of the active component moves per step and nothing else does; fields for Lemma 4 (whole component; clique in a 3-part), (V), (C) and the profile (3,4,2). **The fields are assumptions** |
| | `BK.Good.join`, `Good.pair` | (J) and (P) for parts given by a function |
| | `BK.Hist.club_after`, `Hist.enter` | (D): a K4 without the vertex that moves is a K3 whole component at the next time; a vertex that enters the bipartite part next to e puts e in the new active component |
| | `BK.Hist.lemma_S`, `Hist.lemma_S_consec` | **Lemma S from the move sequence**, no view among the hypotheses; for consecutive mates (patterns I, III) the hypotheses are the two K4s, the two moves, that g never moved, and the K2 component entered |
| | `BK.Hist.lemma_S'`, `Hist.lemma_X`, `Hist.lemma_K`, `Hist.prop_III` | Lemma S′, Lemma X = X2, Lemma K, Proposition III (with its binding step) from the move sequence |
| `BK/Dynamics.lean` | `BK.Hist.loc_const`, `loc_after`, `club_not_act`, `club_before`, `k4_of_send`, `club_step`, `club_absorb`, `club_persist`, `arrival` | **(D), derived from the fields:** a vertex keeps its part while it does not move; a K3 whole component is never the active component; arrival (the new K4 is the arriving vertex plus a K3 that was a whole component); every K4 after time 0 is the last arrival plus a club; persistence (a club is, one step later, still a club or absorbed with the arrival) |
| `BK/Partition.lean` | `BK.exists_isMin`, `BK.start_fits`, `BK.Enum.dfin`, `BK.glue8` | **finiteness and the first partition.** For an enumerated type, `Emb A B` is `|A| ≤ |B|`; an enumerated type is Dedekind finite; if a (3,3,2) partition exists, a size-first minimum one exists; in a graph with maximum degree at most 9 and no 8-colouring the left-out vertex has at most three neighbours in one of the two 3-parts. Used by `partition` in the skeleton. |
| `BK/Sender.lean` | `BK.Hist.witness_structure` | if a club sends e and later n into the bipartite part, e ~ n, and the second K4 has a never-moved member g ≠ n (not the start vertex), then the first K4 is {e, n, g, r}, the club is not active in between, and the second K4 is {n, g, r, w} |
| | `BK.Hist.sender_idle_or_once` | with no hypothesis about a witness: the sender is idle between its two sends (Lemma S, or the case X1) or active exactly once (the case X2); the two K4s and the clubs in between are named |
| | `BK.Hist.witness_K6`, `Hist.witness_K6'` | **Lemma S from the fields of `Hist` alone, every pattern: the witness case of the K2 lemma is complete in `Hist`** |
| `BK/HistorySanity.lean` | `BK.hist9` | a three-move sequence in K9 that satisfies every field of `Hist` and the hypotheses of `Hist.lemma_S` and `Hist.lemma_S_consec`: the structure is consistent |
| `BK/K6Statement.lean` | `BK.K6Statement`, `BK.BK9Statement` | the target statements for graphs on `Fin n`, as definitions. **Not proved.** `BK.k6_of_bk9` (the second implies the first) is a sanity lemma |

In `Exchange.lean` sizes are compared by injections (`Emb A B`: A injects into B), so no counting and no Mathlib
is needed; `IsMin` is the size-first minimum in that form, and finiteness enters only as `DFin` (an injective
self-map of a subset is onto it). For a finite graph this is the minimum of the notes; that equivalence is not
formalised. Lemma 4 itself is an input to the virtual move, not proved. The same text is the library folder
`formal/Konigsberg/Areas/Coloring/Mozhan` of the Konigsberg repository, where the pinned Lean 4.31.0 toolchain
builds it and the axiom gate covers 17 of its theorems (CI on `48e3ed4`, 20 December 2026 UTC). `Witness.lean` is
`Mozhan/Witness.lean` there, with a Mathlib form of Lemma S (`lemma_S_simpleGraph`: not 8-colourable and the four
views ⇒ not `CliqueFree 6`); `History.lean` and both sanity files are there too. CI green on `faaf0b3` (20 December 2026 UTC), live axiom gate on 19 theorems of the two files.

The first three files are the colouring facts that need no minimality. The proof of 6(a) is simpler than the one in
`research/swap/hist/K2X.md` §9(f): the triangle keeps its colours, u takes the colour of x3, and everywhere else in
P one pair of colours is exchanged; the number of colours is arbitrary.

`lemma6a_z3.py` (Z3, log `lemma6a_z3.log`) checks the statements of `Lemma6a.lean` a second way, as SMT queries.

**What "snapshot form" means.** Each K6 lemma of `Witness.lean` takes as hypotheses (a) the adjacencies that the
history gives directly (K4-mates, an entry into a K2 component) and (b) a few *views*: for a named vertex, a
partition of the other vertices into three properly coloured sets with a named K3 or K2 whole component and a
degree bound. From these it derives the K6 with no further input. That the views exist with these properties at
the moments the note names is **not** checked: it is the move sequence and Lemma 4. So these theorems check the
last step of each K6 in `docs/archive/K2_HAND.md` (which adjacencies follow from which views), not the K2 lemma.
`BK/WitnessSanity.lean` checks that the hypotheses of `lemma_S`, `lemma_S'`, `lemma_K`, `lemma_X` and
`lemma_D4` are jointly satisfiable (in K9, which has no colouring with 3 + 3 + 2 colours: `noCol9`), and that
(J) fails without the hypothesis that the graph is not 8-colourable. So no lemma holds for lack of models; that
is all it shows.

## What is NOT checked: everything else

A Lean proof of χ = Δ = 9 ⇒ K6 would need all of this, and none of it exists:

1. The statement in Konigsberg with Mathlib's `SimpleGraph` (milestone M2), and its equivalence with `K6Statement`.
2. The rest of the static lemmas for a size-maximum, σ-minimum (3,3,2) partition that use minimality: Cranston–Rabern
   Lemma 4 beyond its first step (exchange along shortest paths, then Brooks' theorem for maximum degree 3), F6,
   the even-path fact for the bipartite part. (`Exchange.lean` has the exchange step and the degree bound next to u.)
3. The move sequence: moves keep the potential, each vertex moves once, clubs, activations, the start convention,
   the rules and that they can be followed together.
4. Proposition L9 (3-part clubs) and Theorem T′ (path clubs): hand arguments of several pages each.
5. The K2-club step. There is now a hand argument for every case (`docs/archive/K2_HAND.md`); `Witness.lean` checks its
   tools (J), (P), 6-S(b) and its K6 lemmas in snapshot form, and `History.lean` derives Lemma S, S′, X = X2, K and
   Proposition III from a move sequence. Missing, in `Hist`: the remaining fields (each vertex moves once; an
   arrival in a 3-part joins a K3 whole component; "exactly three neighbours in a 3-part form a K3 whole
   component", Lemma 4(2); the nine neighbours of a vertex of degree 9); the classification into patterns and
   into witness / X1 / X2; the ledger cases of §2–§3c (about twenty, each longer than Proposition III);
   appendices A, A′, B; D4 and 6-S(b) in history form. And, outside `Hist`: that a counterexample has such a
   sequence (items 2 and 3).

Steps 2–4 need finite sets and cardinalities, so Mathlib; it could not be fetched here (its cache host is not on
the network allowlist). Konigsberg's CI does build with Mathlib (about three minutes a run), so Mathlib work is
possible through that repository, one push at a time.

Rough size of what is missing, as an estimate and not a plan with dates: the move sequence and its invariants
(item 3) are a new development of a few thousand lines; Lemma 4 needs Brooks' theorem for Δ ≤ 3, which Mathlib
does not have; Proposition L9, Theorem T′ and the K2 case analysis are about fifteen pages of dense hand
argument. Nothing here suggests the Lean proof of the theorem can be finished in days.
