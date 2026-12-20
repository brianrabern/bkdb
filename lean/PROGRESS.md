# The Lean proof of K6 at Δ = 9: what is done and what is left

Updated 20 December 2026. Rule (owner): the theorem is *proved* when `K6Statement` has a complete Lean proof.
**It does not.** This file is the list of what such a proof consists of, with the state of each item.
"Done" means: in `lean/BK/`, compiled with no `sorry`, standard axioms only (`lean/check.log`), and built in
Konigsberg's CI.

## A. Outside the move sequence

| # | Item | State |
| --- | --- | --- |
| A1 | Target statement | done in core Lean (`K6Statement.lean`); the Mathlib form is not yet stated in Konigsberg |
| A2 | Reduction: a counterexample gives a 9-critical graph with Δ = 9 and ω ≤ 5 | not started |
| A3 | A size-first minimum (3,3,2) partition with one uncoloured vertex exists | not started |
| A4 | Lemma 4 under the size-first potential (K4 or odd cycle; whole component; degrees) | exchange step and the degree bound next to u done (`Exchange.lean`); the rest needs Brooks' theorem for Δ ≤ 3, which Mathlib does not have |
| A5 | The rules can be followed: a counterexample has a move sequence satisfying every field of `Hist`, as long as no club is exhausted | not started |
| A6 | The end of the proof: from "no club is the first to be exhausted" to a K6 | not started |

## B. Inside the move sequence (`Hist`): no club is the first to be exhausted

| # | Item | State |
| --- | --- | --- |
| B0 | The structure `Hist`; (D): frame, departure, entry, arrival, persistence, "every K4 is an arrival plus a club" | **done** (`History.lean`, `Dynamics.lean`); consistent (`HistorySanity.lean`) |
| B1.1 | K2 clubs: tools (J), Pairing, 6-S(b) | **done** (`Witness.lean`, `History.lean`) |
| B1.2 | K2 clubs: the witness case (Lemma S), every pattern, from the fields alone | **done** (`Sender.lean`: `Hist.witness_K6`, `Hist.witness_K6'`) |
| B1.3 | K2 clubs: the sender between its two sends is idle (Lemma S or X1) or active exactly once (X2), with the K4s and the clubs in between named | **done** (`Sender.lean`: `Hist.sender_idle_or_once`) |
| B1.4 | K2 clubs: three entrants give two mates; patterns I, II, III | not started |
| B1.5 | Fields still missing for the ledgers: the nine neighbours of a vertex with profile (3,4,2); "exactly three neighbours in a 3-part form a K3 whole component" (Lemma 4(2)); at least three neighbours in each 3-part | not started |
| B1.6 | K2 clubs: the extremal leaves of `docs/K2_HAND.md`: I (i), (ii), (iii) j = 1, (iii) j = 2, (iv) j = 1, (iv) j = 2; III idle, III active once with p_b = 1, III active once with p_b = 0; II j = 1: w1 = a, w1 = b (A′), (0,0), (0,1), (1,0), (1,1) three ways; II j = 2: (0,0) two ways, (0,1), (1,0), (1,1) four ways. About 24 leaves | 0 of 24 complete. The K6 of two of them is done as a lemma with the situation as hypothesis (`Hist.lemma_K` for I (i); `Hist.prop_III` for III idle); `Hist.lemma_S'`, `Hist.lemma_X` are used by several |
| B1.7 | K2 clubs: appendices A (ping-pong), A′, B; D4 in history form | not started (`lemma_D4` exists in snapshot form) |
| B2 | 3-part clubs (Proposition L9, after Cranston–Rabern Lemma 9) | not started |
| B3 | Path clubs (Theorem T′: Parity, Lemmas R, G, H, H′, Propositions C, D, E, F, canonical exit, rule C′) | not started |

## C. Assembly

| # | Item | State |
| --- | --- | --- |
| C1 | `K6Statement` from A and B | not started |

## What the done items establish

For any move sequence with the fields of `Hist`: if a club of a 3-part sends two of its vertices into the same K2
component of the bipartite part and the K4 of the second send has a never-moved member besides the vertex sent,
the graph has a K6. Nothing is assumed about the structure of the two K4s: it is derived.

## Honest size

B1 alone has about thirty items left and each extremal leaf is longer than anything done so far. B2 and B3 are
each comparable to B1. A4 and A5 are of a different kind (Mathlib, Brooks) and have not been attempted. This is
many sessions of work. No date is offered.
