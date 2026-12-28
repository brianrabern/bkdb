# Local choices in the sink

[Exchange rules](Simultaneous.lean) · [Separation](Exchanges.lean) ·
[Witness data](LocalShape.lean) · [Proof](SHUFFLE.md)

A position is any partition reachable from a specified position in a
sink. A report is any critical witness at that partition. The fixed
vertices stay fixed throughout the sink. The only conflict we test is
**two distinct active highs in a report marking the same vertex**.

## What survives a move

At the current position take a full release group with $p$ members
and any $p-1$ common replacements as in [Rows at a sink](SINK_ROWS.md).
An exterior contact qualifies when at most $p$ vertices of this
combined set see it.

A prescription names the carrier, a vertex to keep across and a
contact it sees. A position respects the prescriptions if each
prescribed group has *some* choice of replacements containing all
its held vertices and keeping all its prescribed contacts qualified.
That single choice must work for all prescriptions in the group.
A group without prescriptions is unrestricted.

Any two active highs can be tested for a conflict using different
allowed choices, even in one group. To settle it, use the choice
of the departing high. After exchanging it for an unheld replacement,
the combined set has not changed. This certifies every old prescription
of that group and the new one. Other prescribed groups retain their
choices by disjointness. The full row sizes are unchanged because
each carrier has four vertices opposite and the same fixed vertices
here. This proves [the move rule](Simultaneous.lean).

Every prescribed contact is absent from every respecting witness
by the trial test. The high left behind at a conflict is therefore
disabled. The [debt argument](SHUFFLE.md#what-to-hold) terminates
because every step holds a fresh vertex across. We need no permutation
of places and no claim that the available carriers are constant.

## From witnesses to the theorem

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
