# The fixed set and the simultaneous board

[Closure](FixedClosure.lean) · [The board](Simultaneous.lean) ·
[Witness data](LocalShape.lean) · [The reduction](WitnessBoard.lean)

Fix a side $X$ in a sink of the moves in [Motion](Motion.lean).
Call the nonreleases in $X$ fixed. We want one set $F$ at every
position with the following two properties for **every** critical
witness $J$ on $W$.

1. Every fixed vertex of $W$ belongs to $F$.
2. If $v$ belongs to $W$ and is fixed, every neighbour of $v$ in $F$
   belongs to $W$.

The first property keeps the qualifying neighbours and the reserved
triangles. The second lets exclusion of a fixed vertex propagate to
its fixed neighbours.

## Cut off just the first vertex

Write $v\to z$ if $v$ is fixed and a counted tree component $C$
of $X-v$ has $z$ as its **only** neighbour of $v$. Delete from the
fixed set just the heads of these arrows to obtain $F$. The arrows
here describe attachments to trees and are independent of the path
diagram on spare places.

**A head lies in no witness.** If $v$ lies in the witness, the
[remainder lemma](../bk9-core/Proof/Partition/Saturation.lean) keeps
$W-v$ out of $C$. Otherwise connectivity would put all of $W$ in
the tree. The minimum degree four of the witness contradicts the
tree's incidence bound.

**Every missed side neighbour is a head.** Suppose $v$ is fixed in
$W$ and sees $z$ outside $W$. On reinserting $v$, count its witness
neighbours and $z$. This gives at least five edges. Every counted
component lost in the insertion touches $v$ and misses $W-v$.
Unless $v\to z$, each such component has a contact other than $z$
to pay for its loss. The saving on deleting $v$ is then at least
five, making $v$ a release. This proves both properties at one
position.

**A move cannot create an attachment.** Suppose $x$ leaves and $w$
enters. Consider $v\to z$ afterwards. No release lies in the attached
tree, since a release forces [two contacts](ShoreCapacity.lean).
In particular $w$ is outside it. The tree was therefore present in
the common graph. For it to be new, $x$ must have touched it.

Every side neighbour of $x$ belonged to the departing witness $J$.
The tree would therefore meet $J-x-v$. This remainder is connected.
If $v$ is absent this is two-connectivity. Otherwise $v$ is fixed
before the move as well, hence low, and both ends of any separating
pair would have to be high. The tree would contain the whole
remainder, including the release mate of $x$. That mate still
releases, a contradiction. This is [Pendant.before](Pendant.lean).

Both fixedness and the attachment relation pull back along walks.
The return walk in the sink gives equality. Thus $F$ is constant.
This proof uses only the counted trees already present in the cost.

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
high is active in a listed row if it has an adjacent surviving high
there. [Layout.rules](Simultaneous.lean) proves all nine board rules
without any local shape hypothesis. [BoardWitness](BoardWitness.lean)
constructs two qualifying choices for every live high and the
first-return walk for an active high with the specified slack set.

## Input to the simultaneous board

[ThreeEdges.from_witnesses](WitnessBoard.lean) proves
`WitnessInput → ∀ k, 9 ≤ k → Bridge.BKat k`. The hypothesis asks for
one of the following for each witness at a sink.

* Produce the [terminal obstruction](Walk.lean), intended for the
  Ore case.
* Produce [LocalShape](LocalShape.lean), the suppressed graph and
  its census. This includes criticality, the degree and incidence
  conditions of [Census.Shape](Count.lean), and identification of the
  live highs, fixed triangles and suppressed endpoints. The census
  must work for any two surviving fixed low neighbours at each live
  high. With no endpoints the graph and vertex set must be the original
  witness.

The board supplies the actual choices, exchanges, closure and walks.
[Local geometry](LOCAL_GEOMETRY.md) supplies the second alternative
for every non-Ore witness and narrows the first to the residual Ore cases.
