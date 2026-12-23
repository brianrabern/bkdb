# Moving a stationary nine

A quiet nine consists of a triangle $T$, two nonadjacent tips $x,y$
seeing $T$, and a four-clique split into two pairs, one seen by each
tip. None of the seven lows is releasable. Under the original moves
the nine stays put. We now allow either tip to leave even though it
has no adjacent release.

**Theorem.** In a minimum counterexample, either there is an
eight-colouring or on one side there is a nonempty closed family
with the following properties.

* There is at least one Ore support in every state. All are quiet
  nines, pairwise disjoint.
* At either tip there are at least two different legal replacements.
  The opposite four and the tip form the entire carrier, a five in
  which every vertex is permitted.
* Every trial at the tip removes precisely its nine, replacing it
  by a disjoint nine through the entrant.

See [colour_or_rotation](NineEndgame.lean). The idea of counting
representatives of the surviving configurations comes from
[Wang, §6](https://arxiv.org/pdf/2612.33470v1#page=25).
Here we minimize just the number of Ore supports. We need no
second optimization over packs.

## Expose the tip

The only four on the side through $x$ is $T+x$. If it extends
to a five, the extra vertex belongs to the opposite four of $x$.
The other tip $y$ misses that whole four. Otherwise the opposite
fours coincide, and the carrier rule forces $xy$. The two fours
through the completion now give the local list-colouring obstruction
in [NineExposure](NineExposure.lean) and [OpenNine](OpenNine.lean).
Thus $x$ is clear even of unrecorded extendible fours.

In an unsplit row with every partner held, the supply inequality
forces a clique of order at least seven. The two sides of a large
clique through an exposed tip leave no room for this obstruction
([NineSeat](NineSeat.lean), [NineLarge](NineLarge.lean)).
At a split six any second vertex on the tip side sees an outside
triangle in the nine and misses the centre of the split. Counting
on one index gives an unheld trial [in this case too](NineSix.lean).

## A cut after deletion

Delete any vertex of a 5-critical graph of maximum degree five.
A cut with $e$ edges in the remainder pays for two old cuts of
size at least four. The deleted vertex pays at most five, so
$2e+5\ge8$. In particular the remainder has no bridge.

Every outside attachment of a quiet nine is by a single edge.
After exchanging $x$ for $w$, delete $w$ from a putative new
critical witness meeting the nine. [The cut bound](NoBridgeAfter.lean)
traps the remainder inside the old nine. On these vertices $w$
sees only neighbours of $x$ and misses some $z\in T$ by exposure.
Mapping $w$ to $x$ pulls back a four-colouring of the old witness
minus $xz$. This proves [disjointness](NineEscape.lean) for **all**
new critical witnesses.

## Count supports once

Minimize the number of Ore vertex sets over reachable partitions,
allowing all steps at witness highs that preserve the selected
family. Walk from there to an ordinary sink. Every Ore support at
the sink is quiet. It was quiet all the way back, since an ordinary
entrant has an adjacent release and old releases persist. Minimality
therefore makes every original Ore support quiet
([NineMinimum](NineMinimum.lean)).

Try a tip. A walk from the new state to an ordinary sink must recover
at least the original count. Hence some quiet nine in the new state
contains the entrant. Every critical support there meeting this
nine equals it, again by the single-edge attachments. All other
Ore supports already existed, so we have exact replacement and
another minimum.

The departing and entering tips have no common neighbour left
on their side. Such a neighbour would lie in both nines by saturation.
Consequently their carrier is just the five. An outsider missing
only one vertex of the five would have to miss one of the exchanged
tips, and clearance in the two states excludes both possibilities.
See [NineShift](NineShift.lean). The [weighted vacancy count](VACANCY.md)
now leaves [two unheld trials](NinePair.lean).

## From the last obstruction to the theorem

[The moving nine](ROTATION.md) rules out a closed family of such
replacements. Hence the minimum is zero. Walk to an ordinary
sink and apply the simultaneous board there. No Ore witness can
appear, and the board excludes the non-Ore witnesses. Repeat for
the other side, transporting the first colouring at each step.
[from_rotation](NineEndgame.lean) checks this implication for all
degrees at least nine.
