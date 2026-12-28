# The simultaneous board

[Fixed triangles](Pendant.lean) · [The board](Simultaneous.lean) ·
[Witness data](LocalShape.lean) · [The reduction](WitnessBoard.lean)

Fix a side $X$ in a sink of the moves in [Motion](Motion.lean).
The nonreleases in $X$ form the same fixed set throughout the sink.
Two fixed vertices are [equivalent](Exchanges.lean) when every witness
at every board position contains both or neither.

The only equivalences we need are equality and membership in a common
fixed triangle. If a witness contains $v$ and misses its side neighbor
$z$, where $v$ is fixed, then $z$ is the unique contact of $v$ in a
counted component of $X-v$. On a fixed triangle the third vertex
would be a second contact in this same component. This proves
[`fixed_triangle`](Pendant.lean) at each position separately.

## Make all choices at once

At a position call a carrier available if its **whole** row of
releases admits a ready domain as in [Rows at a sink](SINK_ROWS.md).
Start at **any position in the sink**. For every available carrier
choose one such domain. Give each spare a permanent place named by
the carrier and the original spare.

A [board position](Layout.lean) records a reachable partition and a
permutation tracking the spares. Each chosen domain must still be
the union of its full row and its current spares. Outside the chosen
domains every vertex must be on its original side. The identity
permutation works initially.

To use a spare, exchange it with the departing high. This preserves
the domain. Distinct carriers have disjoint ready domains, so all
other places stay put. Four opposite occupants and the constant
fixed set determine each row size. Hence every chosen row stays
full. [Position.advance](Advance.lean) verifies these facts and
preserves the sides of all vertices outside the domains.

**No new carrier becomes available.** Its domain would be disjoint
from every chosen domain. Thus its entire row and its spares are
on their original sides. Follow a return walk in the sink. By
[domain persistence](Persistent.lean) the same domain works at the
start, and [the row size](FullRows.lean) is unchanged, so this was
already the whole row. We would have chosen that carrier.

[Position.complete](Layout.lean) proves equality of the available
sets for board positions. The return walk can use ordinary moves.
Only the endpoints of that walk need agree outside the chosen domains.

A report is an actual critical witness at a position. A surviving
high is active in a listed row if it has a high mate there.
The mate may be an endpoint of a detachable four. [Layout.rules](Simultaneous.lean) proves all seven board rules
without any local shape hypothesis. [BoardWitness](BoardWitness.lean)
constructs two qualifying choices for every active high and the
first-return walk for an active high with the specified slack set.

## Input to the simultaneous board

[ThreeEdges.from_witnesses](WitnessBoard.lean) proves
`WitnessInput → ∀ k, 9 ≤ k → Bridge.BKat k`. The hypothesis asks for
one of the following for each witness at a sink.

* Produce the [terminal obstruction](Walk.lean), intended for the
  Ore case.
* Produce [LocalShape](LocalShape.lean) for the original witness.
  Each live high marks two low neighbors. A detachable endpoint
  marks its two private contacts inside the four. All other live
  highs are active and mark qualifying neighbors.

[The holds and the direct count](SHUFFLE.md) give the non-Ore proof.
[Local geometry](LOCAL_GEOMETRY.md) also gives the reductions for
the residual Ore cases.
