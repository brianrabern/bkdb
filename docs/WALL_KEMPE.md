# A support cannot transpose the vetoes of a wall

Suppose we follow a [chain of vetoes](VETO.md) from a wall until we
reach a row we can recolor. Recoloring it releases the last veto.
What happens at the other end of the chain?

**Every outside veto on every wall panel keeps its color.** This
holds for any recoloring of a support between trapped minima. If
the wall set stays the same, each nonwall clique objecting at a
panel row has a support that works both before and after the move.
In particular the [two-clique swap](VETO_BRANCH.md#3-changing-the-veto-color)
cannot be caused by the row at the end of our chain.

There is also a choice of recoloring realized by a Kempe component
on **one or three vertices**. With this choice we can follow the
chain as far as the first lost link without any veto changing color.
There a clique keeps its permutation, keeps its veto, and keeps
another support. The difficulty is to continue along that other
branch. We give a local example below.

These statements hold at every order in the fully occupied model.
[One extra blank](ONE_EXTRA_BLANK.md) now proves colorability and
width-two repair in this model. Width-one repair and the full
Conjecture 12.1 remain open.

## The setting

The high vertices form disjoint four-cliques. Each high vertex
(a *port*) sees two independent low vertices (*rows*). The eight
rows at a clique are distinct. Each row meets four cliques. A low
coloring with one blank is *live* if we can permute the four colors
at each clique avoiding the colors on its incident rows. A wall
has six rows of one color on three ports. These six rows are its
panel.

Work at a [trapped minimum](RAINBOW.md). We cannot finish by the
allowed one-blank moves, and the number of walls is least among
reachable live states with this blank. A clique vetoes a color
at a row if giving the row that color destroys liveness there or
creates a wall there. A clique can veto at most one color at an
occupied row. A row is *free there* if it faces no veto there.

Write $x \xrightarrow{q} y$ when the nonwall clique $q$ objects at
$x$, the colored row $y$ is incident and free there, and every
change at $y$ makes $x$ free there. We call $y$ a support. It need
not support a panel row. A row is *ready* if it has a different
color vetoed nowhere.

## One row, one Kempe component

Change a row $y$ from $a$ to $b$, keeping the state live. At each
clique use a common legal permutation if possible. Call a clique
*forced to switch* if there is no common permutation.

At such a clique the port $i$ of $y$ must carry $b$ before the edit
and $a$ after. Otherwise a permutation would survive. Let $j$ carry
$a$ before and $k$ carry $b$ after.

**Claim.** $j=k$. By [transfer](RAINBOW.md), a movable port sees
each fixed color among its two rows. So $k$ was fixed before the
edit. Otherwise it saw $b$, which it still sees since $k\ne i$.
Similarly $j$ is fixed afterwards. If $i,j,k$ are distinct, the
fourth port is movable both times, since there are at least two
movable ports. It sees $a$ and $b$ and also the old color of $k$,
a third color. Impossible.

Hence we can simply swap $a,b$ on $i,j$. The other two ports are
movable and each sees both $a,b$. On $i,j$ the only row colored
$a$ or $b$ is $y$, since every other row must accept both
orientations. This also shows that from this state only one
single-row edit can force this clique to switch. Any such edit
must exchange two fixed ports and change the unique row of those
colors on them.

Consequently in the graph with the blank deleted the entire
$a,b$ component of $y$ is $y$ together with the edge $ij$ of each
forced clique. At a clique with a common permutation the port of
$y$ avoids both colors. The exchange is legal under the
[width-one rules](WIDTH.md). Only the blank and $y$ can lack a
common safe color. The choice of initial permutations matters.
We make it while keeping the low coloring fixed.

## The third color

Two local facts do the work.

1. **A forced clique is free at $y$.** To accommodate any new
   color use one of the two orientations. No wall can be created,
   since at least one of the two untouched mixed ports lies on
   every panel.
2. **The clique of a link $z\xrightarrow{l}y$ cannot be forced.**
   At a forced clique each row on the two untouched ports is free
   by the [support lemma](../proofs/bk9-core/Veto.lean)
   (`supportFree`). Each row other than $y$ on the two exchanged
   ports faces a veto in both states. Indeed the mixed ports
   exclude $a,b$, and $y$ determines the orientation even if we
   edit that other row. Thus no objection there can disappear.

Now suppose recoloring a support $y$ changes a veto at a wall
panel row $x$. The panel is unchanged since a support cannot be
a panel row. The three other cliques at $x$ veto its three
alternative colors bijectively. So at least two vetoes change.
By the [direction lemma](VETO_BRANCH.md#3-changing-the-veto-color)
both changes require forced switches. Neither clique is $l$.

Thus $y$ is free at **three** cliques, the two forced ones and $l$.
Its last clique can veto at most one color. Give $y$ a color outside
$\{a,b\}$ that passes this last test. This single edit creates
no wall, so we are still at a trapped minimum. At either forced
clique both orientations now work.
The port of $x$ is movable, and changing $x$ cannot complete a wall
because of the two untouched mixed ports. Hence $x$ is free there,
contradicting the three necessary vetoes.

This is where a third color breaks the proposed obstruction. The
[common support lemma](VETO_BRANCH.md#2-keeping-the-veto-color)
now applies to every nonwall objection on the panel if the wall
set is unchanged.

## How far the exchange travels

For a ready support $y$ ignore its link clique $l$. Each of the
three remaining cliques marks one color. If it vetoes a color,
mark that color. Otherwise mark the color on the port of $y$ in
any old legal permutation. A mark covers every veto and every
possible forced switch, by the two local facts above.

If an alternative color is unmarked, use it. Otherwise all three
alternatives are marked exactly once. Use any allowed one.
At most one clique is forced to switch. The component is an
isolated row or a three-vertex path.

Take a shortest route from a panel to a ready row, minimizing over
reachable minima with the same blank and wall set. Such a route
exists by the [loose row count](VETO.md). A row with at most two
objections is ready. Choose the short exchange above at its end.
Every earlier row is unready in either state whenever we have
retained the route to it. Its incoming clique is free in both
states, using the wall itself for a starting row. Hence its other
cliques veto the three alternative colors bijectively in both
states. These vetoes cannot change since we can force at most one
switch.

If the prefix reached the penultimate row intact, its outgoing
veto would therefore survive, whereas the last link releases it.
At the first lost link we have a surviving veto of the same color,
hence a common support, distinct from the lost support. The clique
has a common legal permutation too. At a forced switch every
surviving objection changes color.

## What a lost link can look like

Return to the first clique of the earlier swap example. Each
column is a port. Number the entries from zero, down each column.
Take $u$ at entry 0, $x$ at 2 and $y$ at 5.

    before         y becomes 2    y becomes 3
    3  3  2  2     3  3  2  2     3  3  2  2
    3  2 [1] 1     3  2 [2] 1     3  2 [3] 1

Changing $y$ releases the veto of 1 at $x$. The veto of 2 at $u$
survives. The high permutation $(2,1,0,3)$ works in all three
displays.

| Color of $y$ | Supports at $u$ | What happened |
|---|---|---|
| 1 | 4, 6 | Initial state |
| 2 | 3, 6 | Entry 4 acquired a mate of its own color |
| 3 | 3, 4 | The port of entry 6 became fixed |
| 0 | 3, 4, 6 | Both old supports survived |

[Direct check](../research/blockers/kempe_fork.py) over all 24
permutations and individual edits, including erasure. This is a
local example. It gives neither a trapped network nor a proof that
the last choice is globally available. The remaining issue is to
coordinate the alternatives at the other cliques of $y$.

## Lean

All statements are in `Reopen.Door`.

* [WallKempe.lean](../proofs/bk9-core/WallKempe.lean) proves
  `samePair`, `kempeLocal` and `kempeStep`.
* [KempePair.lean](../proofs/bk9-core/KempePair.lean) proves
  `oneCenter`, `SplitAt.free`, `SplitAt.blocks` and `SplitAt.releaseThird`.
* [KempeRoute.lean](../proofs/bk9-core/KempeRoute.lean) proves
  `Link.common`, `shortExchange`, `stableBan` and `kempeObstruction`.
* [KempePanel.lean](../proofs/bk9-core/KempePanel.lean) proves
  `thirdColor`, `supportStable`, `supportSurvives` and
  `repairOrFork`. The last starts with one rainbow and gives a repair
  or a reachable exchange exhibiting the surviving branch.
