# The last split rules out the true-twin obstruction

[ore_nine](NineOnly.lean) proves that every 5-Ore witness at a sink
has order nine and no releasable low. The argument works directly
with the splits, without a list of possible graphs.

Write $T$ for a terminal low triangle, $x,y$ for its nonadjacent
tips, and $a,p$ for the two neighbours of $x$ outside $T$.
Suppose $a$ releases. Above nine we choose the triangle and its
orientation so that $a$ is high. Such a choice exists because after
undoing the last split the merged low sees a high. At nine any
releasable low lies in the outside four and sees one tip.

## Only the tip has to move

If $x$ is movable we can run the [return argument](LOCAL_GEOMETRY.md#the-ore-return).
The mate $a$ need only remain releasable. Before the first contact
with the old witness it stays on the side, and the set of fixed
vertices can only shrink along a walk. The entrant sees $a$ because
$x$ and $a$ have the same opposite four. These are exactly the facts
[Domain.walk](DomainWalk.lean) needs.

Here is why a blocked mate still leaves a partner for $x$.
Its carrier is a six-clique $D$ consisting of $x,a$ and the opposite
four. The mate has a recorded four on our side missing $x$, completed
by some $z$ in the opposite four. None of $x,a,z$ belongs to the
central triple used to split labels. Indeed each sees a triangle
outside $D$, namely $T$ for $x$ and the other three recorded vertices
for $a,z$. The triangle intersection bound excludes such a vertex
from the centre. And $z$ cannot enter for $x$ since this would
complete the recorded four on our side.

Thus all potential partners lie in the remaining three places.
If a central triple exists these are exactly its elements. Either
way the partners all have one label. The small-carrier count gives
at least one more partner than sources. For this one label the
hold inequality loses at most one place, and $x$ itself is an
unheld source. At least one partner is free. See
[TwinTags](TwinTags.lean) and [solo_domain](SingleTip.lean).

Consequently $x$ itself is blocked. Its only adjacent release is
$a$, and it has a true twin $w$ in the opposite four. This holds
for **every** oriented terminal tip with a high neighbour above
nine. We will use it again with the roles reversed.

## Two forbidden configurations

The five $T∪\{x,w\}$ and the six $D$ meet in $C=\{x,w\}$.
Their wings $T$ and $D∖C$ are anticomplete. The common neighbour
$p$ outside both cliques has at most one neighbour in $D∖C$, by
[the wing bound](../bk9-core/Proof/WingNeighbor.lean).

1. **A second blocked tip.** If $a$ is itself a blocked terminal
   tip with mate $x$, it cannot see $p$. Otherwise its twin $u$
   belongs to the same opposite four. It differs from $w$ since
   $w$ sees $T$ and $a$ misses $T$ even in the host, by
   [inducedness](OreResidue.lean). Now $p$ sees both $a$ and $u$
   in $D∖C$.
2. **A neighbour of the other tip.** No outside neighbour $z$ of
   $y$ sees both $a$ and $p$. To see why, put
   $U=D∪T∪\{p\}$. The eight vertices of $U∖C$ are common neighbours
   of the twins. Choose two disjoint pairs, each joining a vertex of
   $T$ to a vertex of $D∖C$ other than $a$. Each pair is independent.
   Colour the exterior of $U∪\{y,z\}$ and the four paired vertices,
   requiring equality within each pair. Each paired vertex sees at
   most four exterior vertices. A vertex of $D$ loses the other five
   members of $D$, and a triangle vertex loses two triangle vertices,
   both twins and $y$. Thus the two joined proxies have degree at
   most nine. [two_repeats](TwinColour.lean) checks the clique
   exclusions for the sharp merge lemma as well.

   Restore $y$ while $z$ and the unused triangle vertex are absent.
   Restore $z$ while $a,p$ are absent. Every remaining common neighbour
   can be coloured greedily while both twins are absent. The two
   repeats leave at most six colours on the eight common neighbours,
   hence two colours for the twins. This contradicts minimality.

The two-repeat idea comes from
[Wang, Lemma 7.6](https://arxiv.org/pdf/2612.33470v1#page=30).
[TwinWings](TwinWings.lean) and [blocked_tip](BlockedTip.lean)
isolate the exact incidences it needs.

## Why one of the two must occur

At nine the outside four is a clique, so any outside neighbour of
$y$ gives configuration 2.

Above nine undo the split, merging $x,y$ into a low $q$ in the
smaller graph $H$. **The high $a$ is isolated among the highs of
$H$.** Otherwise its high neighbour would still see $a$ after the
split and hence see $x$ by high clustering. But $a$ is the only
high neighbour of $x$.

An [isolated high](IsolatedHigh.lean) has a terminal triangle $U$
and its other two neighbours are adjacent. At the split that
creates the high, those two are low neighbours of the same low
before the split. Low components are cliques. A later split at
any neighbour would leave a high neighbour forever. So the
triangle and the pair persist.

Apply this to $a$. The vertices $q,p$ are adjacent lows in $H$.
Every common neighbour $z$ of $q,a$ is low by isolation. If
$z≠p$, it sees $p$ because the low neighbours of $q$ form a
clique. In the split it must go to $y$ since $x$ already has
$a,p$. This is configuration 2.

* If $q∈U$, one of the other two members of $U$ differs from $p$.
  It is the required common neighbour.
* Otherwise $q$ belongs to the adjacent pair. Its partner is a
  common neighbour. If this is $p$, the triangle $U$ survives
  the split. Now $a$ is a terminal tip with high neighbour $x$,
  so it too is blocked. This is configuration 1.

This proves [split_bridge](SplitBridge.lean) and finishes the obstruction.

## What remains

[ore_contacts](NineOnly.lean) proves that the only releases in the
remaining nine, its two tips, are isolated among **all** releases
on their side. Every side edge leaving the witness attaches a
counted tree by a single edge. [ore_stationary](NineOnly.lean)
proves that the same witness survives every walk in the sink,
even when another witness justifies a move. Every allowed departure
requires an adjacent release.

The exact open input to [from_nine](NineOnly.lean) is to exclude
this nine under the selected partition hypotheses. An argument
using the present moves alone cannot move one of its vertices.
