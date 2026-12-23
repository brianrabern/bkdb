# Stocktake, 18 December 2026

Nothing below is proved. "Argued" = written by one author (Claude), no second reading. "Computed" = one
implementation.

## The target

G 9-critical, Δ = 9, ω ≤ 5; derive a contradiction (K6 at χ = Δ = 9, milestone M2).

## The chain

| Step | Statement | Status | Where |
| --- | --- | --- | --- |
| 1 | K6 follows if no club is ever exhausted in a suitable move sequence (Lemma 9′) | argued | `docs/archive/K6_REDUCTION.md` |
| 2 | 3-part clubs are not the first to be exhausted (Cranston–Rabern Lemma 9, for a 3-part, a K2 or a path-club partner) | argued, against the paper's own text (`docs/archive/LEMMA9_AUDIT.md`, late 18 Dec); unread | `docs/archive/LEMMA9_AUDIT.md` |
| 3 | K2 clubs are not exhausted | argued and computed (17,376 instances), **only if every active P3 component is a triangle**; the code (`bk_clublocal.tgz`) is not in the repository. With long cycles allowed: recomputed club-locally, 169 of 189 cases refuted, **20 left** (`research/swap/hist/K2X.md`) | `docs/archive/K2_CLUB_LEMMA9P.md`, `research/swap/hist/K2X.md` |
| 4 | Path clubs (4 or more vertices) are not exhausted | argued today under canonical exit with rule C′ (Theorem T′); the twin assumption of Theorem T is removed in §14 | `research/swap/hist/CANONICAL.md` |

## Gaps, in order of weight

1. **Step 3 with long cycles present.** The K2-club lemma assumes no long cycle is ever active. With path clubs in
   play it has to be redone, under the rules now in force (S3F, K2 preference, canonical exit), and its code
   recovered or rewritten. The Parity Lemma (any exhausted cycle, triangles included, has two neighbours that were
   K4-mates) and the club-local reduction of that proof are the natural frame for both steps 3 and 4.
2. ~~Step 4 when the first refill is not a twin move.~~ Closed the same evening by a rule for which end leaves first (`CANONICAL.md` §14, argued, unread).
3. **Second reading.** §1–§12 of `CANONICAL.md` were read by a referee agent the same evening: no error in the
   chain, one gap (the start convention: place the initial vertex in a 3-part and count it as moved; its
   compatibility with steps 2 and 3 is open), two harmless sentences corrected. §14 (the rule for which end leaves
   first, which removes the twin assumption) was read afterwards: correct, two wordings fixed. No person has read any of it. Lemma H and
   Propositions D, E, F are supported by no computed instance.
4. **Must-fail test** (referee): it has no power here, because in C5[K3] and its relatives no size-first partition
   has a path component on 4 or more vertices. A test graph with long path clubs is needed.
5. **Rules.** S3F, FE, the K2 preference and canonical exit are all choices among legal moves, and a blocked move
   (joined components) gives K6 or a reducible configuration by the table in `K6_REDUCTION.md` §4b. That the
   rules (now also the start convention and the rule for which end leaves first) can always be followed together
   has not been written out.
6. **Cranston–Rabern audit.** Their §2 lemmas under the size-first potential were checked through a summarising
   reader, not line by line (no copy of the paper in the repository).
7. **Missing inputs.** `bk_clublocal.tgz`, the iMac 7-mule results.

## Late 18 December: gaps 1, 5 and 6 worked on

* **Gap 6 (Cranston–Rabern audit) and the start convention.** The PDF was in the Downloads folder. Lemmas 4–9
  and Theorem 3 were read first-hand (`docs/archive/LEMMA9_AUDIT.md`): minimality enters only Lemma 4(1), (2); Lemma 9's
  five claims use Lemma 6 between the two clubs and nothing else. Proposition L9 there covers a 3-part partner
  (their proof, K7), a K2 partner (K6) and a path-club partner (the second send would be the exhausting entry).
  The start convention only removes moves, so it is compatible with all of it. Argued, unread.
* **Gap 5 (rules).** Written out in the same note, §5: the rules apply to different active components or are
  nested priorities, and canonical exit always has a vertex to move. Argued, unread.
* **Gap 1 (K2 clubs with long cycles).** Not closed. A new club-local computation that assumes nothing about the
  rest of P3 (`research/swap/hist/K2X.md`) refutes 169 of the 189 ways a K2 club can be exhausted; 20 generic
  histories stay consistent at that resolution, also with consecutive links and with two candidate rules for the
  exit from a triangle. They need the history between the listed moments (the feeders of the November proof,
  plus a feeder out of a long cycle).

So the chain to K6 now has one statement without an argued proof: **a K2 club is not the first club to be
exhausted, in the 20 histories of `K2X.md` §4.** Everything else in the chain is argued and unread by a person.

**19 December, early (second pass on gap 1).** With tie closure (the principle of Proposition D, now applied by the
engine to every exchange), Lemma λ (start with the fewest degree-8 vertices in P3: then every vertex that leaves P3
has degree 9), departed originals and two more listed partitions where needed, **184 of the 189 cases are refuted
and 5 are left** (`research/swap/hist/K2X.md` §8). In four of the five, a and b join the same club, which the model
does not contain yet.

**19 December, day (third pass on gap 1).** All 5 remaining cases are refuted (`research/swap/hist/K2X.md` §9), so
**all 189 club-local cases of a K2-club exhaustion are refuted**: computed with one implementation, the splits into
sub-cases by hand, read by nobody. I 4 needed virtual moves (the uncoloured vertex moves into a 3-part where it has
exactly 3 neighbours, and one of them becomes uncoloured: again a minimum partition). The four cases in which a and
b join the same club C needed C's K4s as listed partitions, and in the last sub-case the K4 of C's third
activation; that sub-case then falls at once to Lemma 6(a), by hand in three of the four cases.

So the chain now reads: step 1 argued; step 2 argued; step 3 **computed (189 of 189), case splits argued**; step 4
argued. No statement in the chain to K6 is without an argument or a computation. None of it has been read by a
person; step 3 has one implementation and no independent check; the hand inputs of step 3 (Proposition L9 and D4,
start convention, Lemma λ, departed originals, the order of bad events) are themselves unread.

## What the history engine now checks

Size-enlarging exchanges (exact), equal-size exchanges that lower σ (exact), recolourings that colour every vertex,
the reducible catalogue, K6, and the lemmas 4, 5(a) (pairwise and component form), 6a, S, F6. Self-test on random
graphs with every admissible partition enumerated: 0 false reports on 9,521 size-maximum partitions and on 4,607
σ-minimum ones; all 5,550 reported recolourings verified as proper colourings. It does not do two-step exchanges.
