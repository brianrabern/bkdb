# The Lean proof of K6 at Δ = 9: what is done and what is left

Updated 20 December 2026. Rule (owner): the theorem is *proved* when `K6Statement` has a complete Lean proof.
**It does not.** This file is the list of what such a proof consists of, with the state of each item.
"Done" means: in `research/club-k6-lean/BK/`, compiled with no `sorry`, standard axioms only (`research/club-k6-lean/check.log`), and built in
Konigsberg's CI.

## The skeleton (top down)

`research/club-k6-lean/BK/Skeleton.lean` proves `k6_at_nine : K6Statement` from named lemmas; `sh research/club-k6-lean/skeleton.sh` lists those
that are still `sorry`. The proof in words is `research/club-k6-lean/PROOF.md`.

| Lemma of the main line | State | Items below |
| --- | --- | --- |
| `critical` | **proved** | A2 |
| `partition` | **proved** (`Partition.lean`: `exists_isMin`, `start_fits`; `Skeleton.lean`: `walk0`) | A3 |
| `structure_lemma` | sorry (Lemma 4 proved: `shape_of`; assembly left) | A4 |
| `shuffle` | **proved** (`Walk.extend`, `Run.move_exists`) | A5 |
| `supply` | proved from the next three | |
| `no_exhaust_three` | sorry | B2 |
| `no_exhaust_edge` | sorry (witness case and the sender's structure proved in `Sender.lean`) | B1 |
| `no_exhaust_path` | sorry | B3 |
| `step`, `walks` | proved | |
| `too_long` | **proved** | |
| `k6_at_nine` | proved from the above | C1 |

**4 `sorry` left at this level** (`structure_lemma`, three `no_exhaust_*`). `move_exists` is proved (`Move.lean`).
Lemma 4 is proved (`Brooks.lean`, `Lemma4.lean`: `shape_of`); what `structure_lemma` still needs is the
assembly: the fields `good`, `deg4`, `deg2`, `tri` of `Hist` from `shape_of`, `reg`, the degree bound and rule S3F.

**20 December 2026: K6 at Δ = 9 has a complete Lean proof by another author and another route**
(`docs/EXTERNAL_K6.md`). What follows is the state of the club argument only.

Two kinds of object: a `Walk` is the bare sequence (positions, moves, optimality, rules); a `Hist` is the
sequence decorated with Lemma 4. `structure_lemma` is the only bridge, so Lemma 4 is proved once. The rules are
a property of one step (`StepOK`: S3F, the order of targets, canonical exit, rule C′). Canonical exit is
conditional ("if a neighbour of the latest entrant has not moved"); stated unconditionally the rule could not
always be followed and `move_exists` would have been false.

`move_exists` will split into: any vertex of the active component can be the left-out one with the partition
still optimal (exchanges along the component; `Exchange.lean`); a vertex that has not moved fits another part
(degree count, as in `start_fits`); the choice of the vertex by the rules (a case distinction).

**Not yet checked:** that the rules as stated are the ones the hand proofs of Theorem T′ use. A wrong
statement would make `no_exhaust_path` unprovable.

## A. Outside the move sequence

| # | Item | State |
| --- | --- | --- |
| A1 | Target statement | done in core Lean (`K6Statement.lean`); the Mathlib form is not yet stated in Konigsberg |
| A2 | Reduction: a counterexample gives a critical counterexample | **done** (`Skeleton.lean`: `critical`) |
| A3 | A size-first minimum (3,3,2) partition with one uncoloured vertex exists, and that vertex fits a 3-part (`partition`) | **done** (`Partition.lean`, `Skeleton.lean`) |
| A4 | Lemma 4 under the size-first potential (K4 or odd cycle; whole component; degrees) | exchange step and the degree bound next to u done (`Exchange.lean`); the rest needs Brooks' theorem for Δ ≤ 3, which Mathlib does not have |
| A5 | The rules can be followed and a move keeps the partition optimal (`shuffle`) | bookkeeping **done** (`Walk.extend`); `move_exists` stated, not started; the exchange step is in `Exchange.lean` |
| A6 | The end of the proof: runs of every length against "each vertex moves at most once" | **done** (`Skeleton.lean`: `supply`, `step`, `runs`, `too_long`, from the lemmas above) |

## B. Inside the move sequence (`Hist`): no club is the first to be exhausted

| # | Item | State |
| --- | --- | --- |
| B0 | The structure `Hist`; (D): frame, departure, entry, arrival, persistence, "every K4 is an arrival plus a club" | **done** (`History.lean`, `Dynamics.lean`); consistent (`HistorySanity.lean`) |
| B1.1 | K2 clubs: tools (J), Pairing, 6-S(b) | **done** (`Witness.lean`, `History.lean`) |
| B1.2 | K2 clubs: the witness case (Lemma S), every pattern, from the fields alone | **done** (`Sender.lean`: `Hist.witness_K6`, `Hist.witness_K6'`) |
| B1.3 | K2 clubs: the sender between its two sends is idle (Lemma S or X1) or active exactly once (X2), with the K4s and the clubs in between named | **done** (`Sender.lean`: `Hist.sender_idle_or_once`) |
| B1.4 | K2 clubs: three entrants give two mates; patterns I, II, III | not started |
| B1.5 | Fields still missing for the ledgers: the nine neighbours of a vertex with profile (3,4,2); "exactly three neighbours in a 3-part form a K3 whole component" (Lemma 4(2)); at least three neighbours in each 3-part | not started |
| B1.6 | K2 clubs: the extremal leaves of `docs/archive/K2_HAND.md`: I (i), (ii), (iii) j = 1, (iii) j = 2, (iv) j = 1, (iv) j = 2; III idle, III active once with p_b = 1, III active once with p_b = 0; II j = 1: w1 = a, w1 = b (A′), (0,0), (0,1), (1,0), (1,1) three ways; II j = 2: (0,0) two ways, (0,1), (1,0), (1,1) four ways. About 24 leaves | 0 of 24 complete. The K6 of two of them is done as a lemma with the situation as hypothesis (`Hist.lemma_K` for I (i); `Hist.prop_III` for III idle); `Hist.lemma_S'`, `Hist.lemma_X` are used by several |
| B1.7 | K2 clubs: appendices A (ping-pong), A′, B; D4 in history form | not started (`lemma_D4` exists in snapshot form) |
| B2 | 3-part clubs (Proposition L9, after Cranston–Rabern Lemma 9) | not started |
| B3 | Path clubs (Theorem T′: Parity, Lemmas R, G, H, H′, Propositions C, D, E, F, canonical exit, rule C′) | not started |

## C. Assembly

| # | Item | State |
| --- | --- | --- |
| C1 | `K6Statement` from A and B | **done as a skeleton**: `k6_at_nine` is proved from five `sorry` lemmas (`structure_lemma`, `move_exists`, `no_exhaust_three`, `no_exhaust_edge`, `no_exhaust_path`) |

## What the done items establish

For any move sequence with the fields of `Hist`: if a club of a 3-part sends two of its vertices into the same K2
component of the bipartite part and the K4 of the second send has a never-moved member besides the vertex sent,
the graph has a K6. Nothing is assumed about the structure of the two K4s: it is derived.

## Honest size

B1 alone has about thirty items left and each extremal leaf is longer than anything done so far. B2 and B3 are
each comparable to B1. A4 and A5 are of a different kind (Mathlib, Brooks) and have not been attempted. This is
many sessions of work. No date is offered.
