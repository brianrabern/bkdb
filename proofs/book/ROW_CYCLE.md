# What a returning obstruction remembers

[The shuffle](SHUFFLE_TALK.md) · [Exit counts](TRANSPORT.md) · [The example](check_row_cycle.py) · [The colouring argument](CommonPorts.lean)

**A core that offered a swap can come back only with exactly the
same occupants of the row.** A core revived by the swap requires
the incoming vertex every time it occurs. Thus the two cores can
never be live together, even after arbitrarily many other moves.

The numerical bound of five in [the transport argument](TRANSPORT.md)
is stronger than necessary. We can drop all bounds on the cores live
at the reference position. There is also a limitation. Even the exact
row information and strong cut bounds admit a three-position model
which is easily four-coloured. The last section explains what a
single colouring tells us that all these counts miss.

## The row

Work in a sink of selected moves on one side of a minimum
counterexample. Write $F$ for the fixed vertices. A core $D$ is a
minimal subset of $F$ which together with the releases needs five
colours at some position. It is **live** at precisely the positions
where none of its vertices are [holes](SINK_INVARIANT.md). A hole is
a fixed vertex one neighbour short of its maximum side degree.

Let $W$ support a critical witness at $s$, with fixed part $D$.
Take an [offer](PrivateSides.lean) replacing the high $x$ by $i$.
In particular there is a second high in a ready row of at least
three, and there are at least two choices of spare.

**Exclusion.** If a witness at $t$ has fixed part $D$, then $i$
is absent at $t$.

Suppose $i$ is present. If $x$ is absent, try replacing $i$ by $x$.
The [trial test](TrialLaw.lean) forces $i$ to see each fixed
neighbour of $x$ in $D$. But [qualification](Qualification.lean)
gives two such neighbours missed by $i$.

So $x$ is present. Match $t$ back to $s$. This fixes $x$ and
preserves edges between releases. Since $i$ sees $x$, its image
lies in $W$ by saturation at $x$. Matching witnesses with the same
fixed part [identifies their supports](TransportCore.lean), so $i$
belongs to the witness at $t$. But $i$ sees at least two fixed
vertices outside $W$. Both are outside this witness too, leaving at
most three of its five side neighbours inside. This proves
[exclusion](CoreExclusion.lean).

**Exact return.** Record for each vertex the carriers containing it,
on both sides. Every swap preserves the number of occupants of each
record class. Suppose a vertex with the records of $x$ was absent at
$s$ and is present at $t$. Since it can visit, [matching by
records](RowMatch.lean) lets us put it in the domain of $x$. Use it
instead of one of the original spares, keeping the same row and
witness. Exclusion applies again. So there are no new occupants of
this class, and equality of the counts proves [Offer.exact_row](ExactRow.lean).

**The other direction.** Suppose a core $A$ comes to life in the
swap. An old hole $z$ in $A$ gained the neighbour $i$. It lies
outside $W$. The [barrier](SpareBarrier.lean) says no witness can
use $z$ while $i$ is away. Hence $A$ requires $i$ whenever live.
The [overlap lemma](HoleOverlap.lean) gives $A\cap D\ne\varnothing$.
See [Offer.revival](CoreRival.lean).

In fact **every fixed neighbour of $i$ outside $W$ is a hole
whenever $i$ is absent**. From any such position walk until the
first entry of $i$. No neighbour of that fixed vertex can leave
before or on the entry step, since the departing high would have
to use it in its witness. So its degree increases on entry and
could not have been maximal. When $i$ itself later leaves, the
authorizing witness contains all these fixed neighbours, at least
two of them. See [SpareHoles](SpareHoles.lean).

## What can keep going forever?

Write $n(D)$ for the intrinsic exit count. Call a core large if
$n(D)\ge4$. The [replay argument](AvoidSmall.lean) allows a choice
of spare that introduces no small minimal support. Every newly live
core has a minimal support through the incoming spare. Thus we can
always make a swap introducing only large cores. Call such an
offered swap on a live core clean.

Here are two sufficient conditions for reaching a four-colourable
side. Both require an offer on at least one live core at each
relevant uncolourable position.

* **One reference.** Suppose every core blocked at $s$ has at most
  three exits. Take a clean swap on a live core. Any revival would
  be large, hence live at $s$, which is impossible by exclusion.
  The live family strictly decreases. Repeat. We only needed offers
  where every live core was already live at $s$.
* **Different references.** Suppose every two intersecting large
  cores can be live together somewhere. Take a terminal class of
  clean swaps. Every core authorizing such a swap must be large,
  since it dies and has to come back on a return walk. Any revival
  would give two intersecting large cores that cannot be live
  together. So there are no revivals, again impossible on a
  return walk. Here assume supply throughout the sink.

These are [colour_by_blocked and colour_by_pairs](RowTest.lean).
The first subsumes the uniform test $n(D)+2h_s(D)\le5$.

**A cycle in one clique.** Suppose every position has an offer on
a live core. Take a terminal class of clean swaps. Follow any imported
vertex $i$ until it leaves again, say for $j$, and draw $i\to j$.
Label the arc by the core authorizing that departure. Each imported
vertex has a successor. For every arc,

* its core has at least four exits,
* it requires $i$ and excludes $j$ whenever live, and
* it contains two specified holes whenever $i$ is absent.

The last assertion follows by applying the preceding argument to
the swap that imported $i$. Consecutive labels can never be live
together. Restrict the imported vertices to one nonempty record
class. This keeps a successor at every vertex, since a swap preserves
the records. Each departing high is adjacent to every other member
of the class, by its carrier. Thus the class is a clique of size at
most eight and contains a directed cycle. A two-cycle is allowed.
Only the names on this cycle are bounded. The witnesses can involve
many other rows.

In particular, at **every** reference position some arc has
$n(D)+2h(D)\ge6$. If a name is absent, its outgoing arc gives at
least eight. If all are present, each arc excludes a present name
and so is blocked. See [CleanClass](CleanClass.lean),
[SpareCycle](SpareCycle.lean), [one_row_cycle](RowCycle.lean)
and [cycle_cost](RowTest.lean).

## Why the counts alone leave room

[This example](check_row_cycle.py) is a graph on which we prescribe
three positions and three candidate supports. It tests necessary
conditions. It is **not** a BK sink, and its supports are not
critical. Run `python3 check_row_cycle.py` in this directory.

Keep two row members $m,n$ and one of $x_0,x_1,x_2$, all five
pairwise adjacent in the host. Each $x_i$ sees its own fixed
triangle $Z_i$. There are three further triangles of releases
$\{p_{r0},p_{r1},p_{r2}\}$ for $r=0,1,2$. The vertex $z_{ir}$
of $Z_i$ sees $x_i$ and $p_{ri}$ in addition to its triangle mates.
The script specifies the remaining common graph.

At position $i$ omit the other two $x$'s. Take as candidate support
the whole side except the other two fixed triangles. Each side has
54 vertices and each support 48. The script checks the following.

* Each release has side degree five. The release graph consists
  of triangles and isolated vertices. The six holes are exactly the
  vertices of the other two fixed triangles.
* Each support has 18 highs and 30 lows. The lows induce a forest
  and a disjoint triangle. Every cut with at least two vertices on
  each side has size at least five. For this last test send five
  units of flow between each pair of disjoint edges. An independent
  shore of size at least two has boundary at least eight.
* Each support has six exits. Its shadow at either other position
  has nine. The transported union inequalities hold. The script
  checks an explicit four-colouring of every side.

## What the colours see

There is a short reason these three supports could never all be
obstructions, whatever the rest of the common graph looks like.

Colour the common graph, leaving out the three $x$'s and the three
fixed triangles. In one row of ports $p_{r0},p_{r1},p_{r2}$, some
$p_{ri}$ has a colour different from those of $m,n$. Give this
colour to $x_i$. Now $z_{ir}$ sees a repeated colour. Colour its
two triangle mates first and $z_{ir}$ last. The other two fixed
triangles extend greedily.

**General form.** Fix a four-coloured graph $H$ and a set $M$ of
its vertices. A candidate $x$ sees only vertices of $M$ in $H$.
Suppose a proposed obstruction lies in $H+x$ together with a
connected set of degree-four vertices. If the obstruction itself has a vertex in this set adjacent to
both $x$ and a port $p\in H$ outside the set, then failure forces
$c(p)\in c(M)$. Otherwise give $x$ the colour of $p$ and colour
the connected set towards the common neighbour, leaving it last.

Thus the graph on all such ports, even from different proposed
obstructions, is $|M|$-colourable. For two stationary neighbours it
must be bipartite. [CommonPorts](CommonPorts.lean) formalizes this
using the existing [list extension lemma](../bk9-core/Proof/CriticalLists.lean).

[One colouring for all the witnesses](SINK_COLOURING.md) now gives
a common release colouring and bounds the departures that can
open a component containing a blank. Extending the colouring over
the fixed vertices and finding enough eligible offers remain the
obstacles to removing density from the
[full proof](SHUFFLE.md#where-density-still-enters).
