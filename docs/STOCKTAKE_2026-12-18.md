# Stocktake, 18 December 2026

Nothing below is proved. "Argued" = written by one author (Claude), no second reading. "Computed" = one
implementation.

## The target

G 9-critical, Δ = 9, ω ≤ 5; derive a contradiction (K6 at χ = Δ = 9, milestone M2).

## The chain

| Step | Statement | Status | Where |
| --- | --- | --- | --- |
| 1 | K6 follows if no club is ever exhausted in a suitable move sequence (Lemma 9′) | argued | `docs/K6_REDUCTION.md` |
| 2 | 3-part clubs are not exhausted (Cranston–Rabern Lemma 9, with a P3 partner where needed) | argued; CR's proofs audited only through a summarising reader | `docs/K2_CLUB_LEMMA9P.md` §4.4, `research/swap/SIZE_FIRST.md` |
| 3 | K2 clubs are not exhausted | argued and computed (17,376 instances), **only if every active P3 component is a triangle**; the code (`bk_clublocal.tgz`) is not in the repository | `docs/K2_CLUB_LEMMA9P.md` |
| 4 | Path clubs (4 or more vertices) are not exhausted | argued today under canonical exit with rule C′ (Theorem T′); the twin assumption of Theorem T is removed in §14 | `research/swap/hist/CANONICAL.md` |

## Gaps, in order of weight

1. **Step 3 with long cycles present.** The K2-club lemma assumes no long cycle is ever active. With path clubs in
   play it has to be redone, under the rules now in force (S3F, K2 preference, canonical exit), and its code
   recovered or rewritten. The Parity Lemma (any exhausted cycle, triangles included, has two neighbours that were
   K4-mates) and the club-local reduction of that proof are the natural frame for both steps 3 and 4.
2. ~~Step 4 when the first refill is not a twin move.~~ Closed the same evening by a rule for which end leaves first (`CANONICAL.md` §14, argued, unread).
3. **Second reading.** Lemmas R, G, H and Propositions C–F of `CANONICAL.md` were all written on 18 December and
   read by nobody. Proposition D is also not machine-checked.
4. **Rules.** S3F, FE, the K2 preference and canonical exit are all choices among legal moves, and a blocked move
   (joined components) gives K6 or a reducible configuration by the table in `K6_REDUCTION.md` §4b. That the four
   rules can always be followed together has not been written out.
5. **Cranston–Rabern audit.** Their §2 lemmas under the size-first potential were checked through a summarising
   reader, not line by line (no copy of the paper in the repository).
6. **Missing inputs.** `bk_clublocal.tgz`, the iMac 7-mule results.

## What the history engine now checks

Size-enlarging exchanges (exact), equal-size exchanges that lower σ (exact), recolourings that colour every vertex,
the reducible catalogue, K6, and the lemmas 4, 5(a) (pairwise and component form), 6a, S, F6. Self-test on random
graphs with every admissible partition enumerated: 0 false reports on 9,521 size-maximum partitions and on 4,607
σ-minimum ones; all 5,550 reported recolourings verified as proper colourings. It does not do two-step exchanges.
