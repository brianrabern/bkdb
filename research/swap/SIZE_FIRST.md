# Size first: the first refill is always a twin move (2026-12-16)

From fork C (`agents/strategy/REPORT.md`), re-derived and checked by the main session. Status of every statement:
**argued**. Not yet read by the referee agent. Setting as in README.md; partitions are written (v; S1, S2, S3) with v
uncoloured, S3 the bipartite part.

## The potential

A move replaces the uncoloured vertex by another vertex of the same part, so |S1|, |S2|, |S3| are invariant under
moves, like σ and c (README Lemma 1). Call a partition **Π-minimum** if, among all admissible partitions, it has
|S3| maximum, then σ minimum, then c minimum. Every partition of a move sequence that starts Π-minimum is Π-minimum.

What survives: every proof that compares the partition only with partitions of the same part sizes, or ends in an
8-colouring. That covers CR Lemma 4(1),(2),(4),(5), Lemma 5(a), the project's 6-R, 6-S, Pairing, Rotation, and
Lemmas 2–5 of this folder (those that enlarge S3 become outright contradictions).
What is lost: F6 in the direction "a P3 vertex moves to a 3-part" (that shrinks S3).
**To audit (open):** that CR's printed proofs of Lemmas 5(b),(c), 6, 7, 9 compare only equal-size partitions.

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

If no twin move ever occurs, no component of P3 is entered twice. Then no K2 club and no path club is exhausted,
and no 3-part club sends twice into the same P3 club, so Lemma 9 for 3-part clubs is Cranston–Rabern's own.
Lemma 9′ would hold for every club, with no triangle-only hypothesis and without the 17,376-instance computation.

> **Twin Lemma (open).** There is a rule for choosing moves under which the first refill never happens; equivalently,
> under which no vertex is ever forced to enter the leftover of a neighbour.

K6 at χ = Δ = 9 ⇐ Twin Lemma + the audit above + second readings of reduction steps 1–3 (docs/K6_REDUCTION.md).

## What is known about the twin move

* It is a symmetry when y has three neighbours in x's part: y goes into x's club and x into y's slot, between two
  isomorphic minimum partitions (fork A, T3). No static argument can exclude it; a rule must avoid it.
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
