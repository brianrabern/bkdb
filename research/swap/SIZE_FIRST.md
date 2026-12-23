# Size first: the first refill is always a twin move (2026-12-16)

From fork C (`agents/strategy/REPORT.md`), re-derived and checked by the main session. Status of every statement:
**argued**. Read by the referee agent the same night (`agents/referee/REPORT2.md`): C1–C4 correct, 0 violations in
133,883 Π-minimum partitions and 216,085 simulated refills; corrections from that reading are marked *[R2]* below.
No refill on a cycle of length ≥ 5 occurred in any simulation, so the dynamic checks cover triangles only. Setting as in README.md; partitions are written (v; S1, S2, S3) with v
uncoloured, S3 the bipartite part.

## The potential

A move replaces the uncoloured vertex by another vertex of the same part, so |S1|, |S2|, |S3| are invariant under
moves, like σ and c (README Lemma 1). Call a partition **Π-minimum** if, among all admissible partitions, it has
|S3| maximum, then σ minimum, then c minimum. Every partition of a move sequence that starts Π-minimum is Π-minimum.

What survives: every proof that compares the partition only with partitions of the same part sizes, or ends in an
8-colouring. That covers CR Lemma 4(1),(2),(4),(5), Lemma 5(a), the project's 6-R, 6-S, Pairing, Rotation, and
Lemmas 2–5 of this folder (those that enlarge S3 become outright contradictions).
What is lost: F6 in the direction "a P3 vertex moves to a 3-part" (that shrinks S3).
**Audit (2026-12-17, done through a summarising reader, not verbatim):** CR's proofs of Lemmas 5(b),(c), 6, 7, 8, 9
do not compare σ with another partition at all; see "Audit of Cranston–Rabern §2" at the end of this file.

*[R2]* A Π-minimum partition need not be σ-minimum (σ_Π > σ_min in 186 of 811 small instances, e.g. Grötzsch ∨ K5:
15 against 12). "Minimum" below always means σ-minimum among partitions with |S3| maximum, and nothing derived for
globally σ-minimum partitions with F6 in the lost direction may be imported. In particular `research/static/static.py`
encodes F6 in all directions; its results cannot be combined with C1–C4 until that direction is switched off.
C1 and C4 really need size-first: on plain σ-minimum partitions C1 fails 81,692 times and 188 first refills have
x ≁ y (Moser ∨ K2).

## Lemma C1 (maximality)

In a Π-minimum partition, for every vertex x ∉ S3 ∪ {v}, G[S3 + x] contains an odd cycle: x has two neighbours in one
component of G[S3] at odd distance.

*Proof.* Otherwise move x into S3. The part it leaves stays colourable, so the partition is admissible with a larger
bipartite part. ∎

## Lemma C2 (refill)

Let y leave an active odd cycle D of P3 at time s, with cycle neighbours z, z′, and let x be the first vertex to enter
the leftover Z = D − y, at time t (each vertex moves at most once). Then x ~ y, or y has two neighbours that entered
P3 after time s and lie, at time t, in one component of P3.

*Proof.* At time t take x uncoloured. Uncolour z instead and colour both x and y into P3: parts
(S_a − y, S_b, (S3 − z) + x + y). The bipartite part would grow by one, so it is not bipartite. x has the single
neighbour z′ in S3 − z. If x ≁ y, x is pendant, so an odd cycle passes through y and uses two neighbours of y in one
component of (S3 − z) + x. When y left, its P3-neighbours were exactly z, z′, and Z has not changed; so its other
P3-neighbours W all entered after s and none is in Z. The component of z′ contains no vertex of W. So two vertices
of W share a component. ∎

## Lemma C3 (two arrivals in one component mean an earlier refill)

A component of S3 changes only by an entry at its two ends followed by an exit from the resulting cycle; components
never merge or split. So if two vertices that entered P3 after time s are in one component at time t, the later of
them entered a component that had already been active: a refill, at a time strictly between s and t.

## Theorem C4

From a Π-minimum partition, with each vertex moving at most once and any choice of moves: every refill (x, y) has
x ~ y or is preceded by another refill between y's exit and x's entry. Hence **the first refill of the sequence is a
twin move**: x ~ y, and (Corollary 4.2) when y left, x was a K3-club vertex adjacent on the cycle to exactly z, y, z′.
Type A refills cannot come first.

## Corollary C5 (what K6 reduces to)

If no twin move ever occurs, no component of P3 is entered twice, so no K2 club and no path club is exhausted
(no triangle-only hypothesis, no 17,376-instance computation).
*[R2]* The further step, that Lemma 9 for 3-part clubs is then Cranston–Rabern's own, is **not established**: it
assumes their proof meets a P3 club only as a twice-entered partner, which depends on the audit above.

> **Twin Lemma (open).** There is a rule for choosing moves under which the first refill never happens; equivalently,
> under which no vertex is ever forced to enter the leftover of a neighbour.

K6 at χ = Δ = 9 ⇐ Twin Lemma + the audit above + second readings of reduction steps 1–3 (docs/archive/K6_REDUCTION.md).

## What is known about the twin move

* It is a symmetry when y has three neighbours in x's part: y goes into x's club and x into y's slot, between two
  minimum partitions with the same component types (fork A, T3). So no potential invariant under that exchange
  separates them. *[R2]* This does not rule out non-potential arguments (ω ≤ 5, a d1-reducible subgraph on the named
  vertices, degree counts), and T3 does not show the configuration exists.
* *[R2]* Fork A's T4(c) has a gap: an adjacent same-origin pair of arrivals can also arise when x_e's other original
  cycle-neighbour exits into x_e's origin part, with no vertex moving between the 3-parts. T4(a),(b) stand.
* Rule R (fork C): in an active K4, use S3F; otherwise send a member whose P3 target has never been active, if there
  is one; from an active long cycle, let leave a vertex without a twin, if there is one.
* Under R the first refill is forced: every unmoved member of the active K4 is bound to a leftover and is a twin of
  its former occupant.
* Ping-pong (y enters the club T of its twin x): by Lemma 5 and fork A's T2, z and z′ are not both joined to T, so no
  other member of T is bound to the same leftover Z. Hence right after the *first* cycle of the sequence a forced
  ping-pong needs x to be the only unmoved member of T, i.e. T has already received two arrivals.

Sanity. K9: every outside vertex closes a triangle with the P3 edge (C1 holds); a refill there is a twin move.
The second entries into K2 clubs that the old engine found consistent are ping-pongs, i.e. twin moves; and in the
referee's simulations on small critical graphs all 12,888 refills had x ~ y. Nothing here contradicts them.

## Audit of Cranston–Rabern §2 under size-first (2026-12-17)

Source: arXiv 1305.3526v3 as rendered by ar5iv, read in five slices through the web-fetch tool, which returns a
small model's paraphrase of each slice and not the text. So this is a structured second-hand reading; a line-by-line
check against the PDF is still worth doing. Status: **argued**.

What CR minimise: σ(P) = edges inside parts, not counting edges at the special vertex v; then d_j(v) − r_j.
Every vertex is in a part; the "uncoloured vertex" of our notation is their special vertex v, and our part sizes
|S_i| exclude it.

| CR item | Where minimality of P enters | Sizes |S_i| | Verdict under size-first |
| --- | --- | --- | --- |
| Lemma 4(1) | moves u along a shortest path to v, u becomes the special vertex, v is coloured in its part | unchanged | holds (also re-proved by the referee, REPORT2) |
| Lemma 4(2) | the move itself; σ unchanged | unchanged | holds |
| Lemma 4(3),(4),(5) | none: degree count or a proper (χ−1)-colouring | — | holds |
| Lemma 5(a),(b),(c) | none: a colouring lemma about a graph split into induced subgraphs with χ additive | — | holds |
| Lemma 6(a),(b) | none: Lemma 5, Lemma 4, colourings | — | holds for 3-part clubs; with a P3 club it is the project's 6-R / 6-S (colouring proofs) |
| Lemma 7 | none: Lemma 6(b), a shortest counterexample, reversal of the move sequence | — | holds (the reversed sequence also starts size-first) |
| Lemma 8 | none: Lemmas 4, 5, colourings | — | holds |
| Lemma 9, Claims 1–5 | none: Lemma 6(a),(b), fullness, "no vertex moves twice", counting | — | holds |
| Theorem 3 | none directly: maximality of the move sequence, Lemmas 4(2), 8, 9 | — | holds |

So the only direct uses of σ-minimality in CR §2 are Lemma 4(1) and 4(2), and both keep every |S_i|.
Consequences:
* The ingredients listed in `docs/archive/K2_CLUB_LEMMA9P.md` (Lemma 4′, 5′(a), Pairing, 6-R, 6-S, [L9-3part]) are all of
  this kind, so the K2-club statement carries over to size-first partitions with its hypotheses unchanged
  (every active P3 component a triangle; second reading of §4.2 and the [L9-3part] rewrite still pending).
  The finite check itself cannot be re-run here: its code is not in the repository.
* What is genuinely lost under size-first remains only F6 for a vertex leaving P3 (a Dec 16 project fact, not CR's).
* *[R2]*'s caveat stands: with a path club as the partner, CR's Lemma 9 has no version of Lemma 6 to call.
