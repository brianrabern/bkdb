# Two orientations in place of the slot matching

This replaces the fractional assignment and Hall rounding in [A353, XV §3](../proofs/bk9-candidates/A353-v2.pdf).
It still uses partner uniqueness (Lemma H), the local tests for marks, and
the geometry in the last cases. Partner uniqueness says that possible
terminal pairs form a matching on the individual candidates. We use that
fact to bound degrees, then orient edges directly between pools.

## The argument in brief

Fix the local reservations of XV §2. Draw the remaining possible terminal
pairs as edges between pools. An edge keeps its candidate at each end.
Ignore edges between exceptional pools and set aside the special cases
below. Call a complete seven with one occupied candidate *rich*.

**Balance the edges twice.** First orient them with indegree and outdegree
differing by at most one at each vertex. Next take just the arrows from
rich to exceptional pools and reorient that subgraph in balance. Its
maximum degree is two. Thus a rich pool now receives at most three arrows,
and an exceptional pool receives at most two, at most one from a rich pool.
All other indegrees are unchanged.

**Give weights to candidates.** Give weight two to reservations and to
heads of arrows from rich to exceptional pools. Give weight one to other
heads and zero elsewhere. With b vacancies, a pool has at most b candidates
of weight two and at most b of positive weight, except that an exceptional
pool can have b + 1 positive candidates.

**Exchange downhill.** Sum the weights of all occupied candidates, even
lows. Whenever a moving high has a cheaper vacant replacement in its pool,
make that exchange. At a stopping state every vacancy costs at least as
much as any moving high there. Hence no moving high costs two. If a moving
high costs one, its pool is exceptional and **every other occupant costs
zero**. The b vacancies and that high account for all b + 1 positive
positions. We never need to predict which vertices stay high after a move.

Consequently among simultaneous terminal pairs

* none joins two nonexceptional pools,
* an exceptional pool has at most one pair going to a nonexceptional pool,
* that pair cannot go to a rich pool, except under the special rule below.

These conclusions hold for **all** witnesses at the stopping state. This
rules out the patterns of pairs described below. No discarded edge has
to be chosen in advance. If A candidates are occupied in total, the
initial weight is at most 2A,
so any sequence of decreasing exchanges stops after at most 2A steps.

## Why the bounds hold

Pool sizes c and occupancies a are fixed throughout the restricted
exchange family. There are b = c − a vacancies. Partner uniqueness gives
at most one incidence per candidate, counting a possible pair just once
over the entire family. Keep parallel edges. The endpoints lie in distinct
pools since tips are nonadjacent. Classify pools by their original
incidences before removing edges.

Use the local reservations of [`Slots/Reservations.lean`](../proofs/bk9-core/Proof/Slots/Reservations.lean).
A red candidate has a protected partner. A plain or empty candidate has
no terminal partner. None can be an endpoint of a moving–moving edge. Strong reds are red.

* At occupancy two with a plain and a red, reserve all nonreds if there
  are at least two reds, and the unique red otherwise. With three
  candidates and one red this is a *special* pool.
* At occupancy three with two strong reds and an empty candidate, reserve
  the nonred if there are three reds, and one red otherwise. This is also
  *special*.

Delete pairs already covered by a reservation. Special pools are exceptional
and have at most one original incidence, since at least c − 1 candidates
are ineligible. Set aside that edge. Each such edge already meets all
three conclusions, including the special allowance against a rich pool.
The other exceptional pools have (c,a) = (3,2) with three original edges
or (4,3) with at least three. Set aside exceptional–exceptional edges.
Let r be the vacancies left after reservations and d the remaining degree.

| Pool | Bound before orienting | Bound after the two passes |
|---|---|---|
| Rich | d ≤ 4, r = 3 | indegree ≤ 3 |
| Exceptional with remaining edges | d ≤ 4, r ≥ 1 | indegree ≤ 2, at most one from rich |
| All others | d ≤ 2r | indegree ≤ r |

For the last line, a reservation leaving any edges has c = 4, a = 2,
one red and a plain, leaving at most two incidences and one vacancy.
With no reservation use d ≤ c when a ≤ c/2. The only other pool sizes
are (3,2) and (4,3), both of degree at most two if nonexceptional.

A balanced orientation exists by joining a temporary vertex to each
odd-degree vertex, orienting Euler circuits, then deleting the temporary
edges. In the second pass the selected arrows have at most two tails per
rich vertex and two heads per exceptional vertex by the first balance.
Balancing this union of paths and cycles gives at most one new head per
vertex. The exceptional indegrees cannot increase.

## Using the result in I and J

The proof uses just the following local consequence of an allowed
exchange. If one pool changes one occupied candidate to a vacancy, all
other occupied sets stay fixed. Thus the sum strictly decreases even if
the new witness has no relation to the old one. A global minimum works,
but a local minimum suffices.

The marks are handled at this same state. A single mark on a terminal
triangle would exhibit a plain and a red high together at occupancy two.
Two marks would exhibit an empty high and two distinct strong reds at
occupancy three. Each configuration uses a reserved high, impossible.
These are the geometric implications of [`MarkTests.lean`](../proofs/bk9-core/Proof/MarkTests.lean),
not extra assumptions about persistence. Thus terminal triangles in the
contracted graph lift to actual terminal pairs.

For a literal replacement of [`Matching.realize`](../proofs/bk9-core/Proof/Slots/Realization.lean)
in a paper proof, one may instead give binary weights. At each exceptional
pool with too many heads, leave one incoming head of nonrich origin
unweighted, possible by the second pass. Give each other head and every
reservation weight one. There are at most b such positions in each pool.
A global minimum then supplies exactly the blocked sets, minimum, safety,
discard and uniqueness clauses of `Matching.Solution`. The three-weight
version avoids choosing even that head.

## Two obstructions eliminate all the larger shapes

Use the two geometric facts [`ReservedOn.isolated` and
`ReservedOn.completion`](../proofs/bk9-core/Proof/ReservedOn.lean)
from the existing proof. Call a high *ordinary* here if its pool is
nonexceptional, including rich pools. The first fact says an isolated terminal tip is ordinary
if every low neighbour sees another high too. The second says that if two
adjacent lows each see three highs with high neighbours, each low sees
both ends of some edge of ordinary highs. Adjacent moving highs belong
to one pool. In what follows count distinct possible terminal pairs,
even if they join the same pools.

After contracting the protected displays, the remaining highs induce
disjoint cliques and the graph is built by low splits. So use **all
eight** [Ore types](SEVEN_STATIC_GRAPHS.md), including the one that
fails the static group test. The cases above order nine fall into just
two patterns.

1. **Isolated tips.** With two split roots, or three whose edges form
   a triangle, the tips carrying the high edges are all in one pool.
   Their opposite tips are isolated among highs. Every low neighbour
   of an isolated tip sees another high, either across the terminal
   triangle or at another split root. Hence at least two terminal
   pairs lead from the same pool to ordinary pools. This violates the
   one-pair bound.
2. **All highs paired.** This covers the split inside a fresh triangle
   at order thirteen and both three-edge types at seventeen. There is
   an edge of lows each seeing three highs, all with high neighbours.
   Hence each low sees an entire ordinary high edge. These two high
   edges are different. At thirteen each low sees only one of the two
   new tips and they see different ones. At seventeen each high has
   only one contact left after its terminal triangle and its high mate.
   Thus at least four highs are ordinary. At thirteen this is every
   high, including both new tips. At seventeen four of the six tips
   contain a whole terminal pair. Both contradict the prohibition of
   an ordinary–ordinary terminal pair.

It follows that the contracted graph has order five or nine. The
orientation does not assert that the parent has this order. In particular
a five can still carry marks, and a nine has just one terminal pair,
so the two obstructions alone cannot finish. For those cases, the binary
version above supplies exactly the hypothesis `sol` of
[`MovingFamily.no_solution`](../proofs/bk9-core/Proof/Endgame.lean).
The remaining hypotheses (including the display and reentry tests)
are unchanged. In the unmarked nine the critical extra-candidate
comparison is in [`NoUnmarked.lean`](../proofs/bk9-core/Proof/NoUnmarked.lean).
The marked case still uses [`LastWitness.lean`](../proofs/bk9-core/Proof/LastWitness.lean)
and the exclusion of a plain occupant at the last special node.

## Why the nine needs geometry

There is a small obstruction to any proof using only pool sizes, partner
uniqueness and free exchanges. Take the six edges of K₂,₃. Give each
vertex one candidate for each incident edge, paired with the candidate
at the other end. At both degree-three vertices occupy two positions,
and at all three degree-two vertices occupy one. Allow every choice and
every substitution. No reservations are needed.

There are only five vacancies for six disjoint candidate pairs. Thus
**every state has a pair with both ends occupied**. Designate the ends
of all such pairs high. All exchanges at those highs are available, every
candidate can be high somewhere, and every pair has one exceptional
end and one nonexceptional end. A state with only one surviving pair is
possible. For instance name the degree-three vertices A,B and the
others 1,2,3. Put vacancies on A1 at A, B2 at B, B1 at 1, A2 at 2,
and A3 at 3. Only B3 survives.

This example satisfies the abstract exchange rules alone. It shows why the
pool argument cannot simply forbid every terminal pair, even when no
two exceptional pools are joined. A lone surviving edge has precisely
the incidence pattern left to check at an unmarked nine. The extra
low in its exceptional pool has to fit an actual second terminal
display. That is information the abstract family lacks.

## Verification and scope

[`TwoPass.lean`](../research/orientation/TwoPass.lean) is a standalone
Lean 4 proof with only `Std`. The theorem `BKOrientation.twoPass` preserves
all undirected multiplicities and degrees and proves the incoming bounds
needed for the weights, under the three numerical hypotheses
[`Diagram.Fits`](../proofs/bk9-core/Proof/Slots/A346.lean). Parallel edges
can be identified arbitrarily within each endpoint pair after orientation.
`BKOrientation.exchange` proves the local minimum count including the
stronger zero-weight conclusion. Run from the repository root with

    lean +v4.31.0 research/orientation/TwoPass.lean

Both axiom audits give only `propext`, `Classical.choice` and `Quot.sound`.
The file does not change the existing Lean 4.37 BK package. The transfer
to its predicates above is a paper argument.

[An independent finite check](../research/check_two_pass_obstructions.py)
tests every subset of highs as the exceptional set in each Ore type
under the four clauses of `ReservedOn`. The surviving counts by type are
1 at order five, 3 at nine, and 0 in each of the six larger types.
It also checks all 72 states of the K₂,₃ example.

In particular the [seven static graphs](SEVEN_STATIC_GRAPHS.md) alone do
not justify jumping directly to this conclusion. Protected contractions
produce marks. Before excluding marked terminal triangles, a terminal
pair of the contracted graph need not be an edge in the graph of pairs
we oriented.
