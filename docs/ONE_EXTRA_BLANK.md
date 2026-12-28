# One extra blank

**Theorem.** Let $G$ be a finite simple graph of maximum degree at most
five. Suppose the vertices of degree at most four are independent,
the vertices of degree five induce a disjoint union of four-cliques,
and every vertex outside each such clique has at most one neighbor
in it. Then $G$ is four-colorable.

Thus the independent-low, four-clique case of [Conjecture 12.1](HIGH_CLIQUES.md#2-the-conjecture)
admits no five-critical graph at any order. The theorem makes no
criticality assumption. The [Lean statement](../proofs/bk9-core/ClearGraph.lean)
concludes `G.Colorable 4`.

The idea is to allow a blank to move through the low vertices.
On reaching a clique, the blank can usually leave in several ways.
There is one configuration in which it can get stuck. Six low
vertices are then the same color. Any **one** of the six can be
erased to break that configuration. Try the six erasures separately
and count their searches together.

## The game

Call the high vertices of a clique its *ports*. Each has two low
neighbors. The eight lows at a clique are distinct. Call the lows
*rows*. A row meets at most four cliques.

Partially color the rows from four colors. The coloring is *live*
if each clique has a legal permutation of the colors on its ports,
one avoiding the colors of the assigned rows at each port. The
cliques can choose their permutations independently. A *panel*
consists of the six rows at three ports. A clique is a *wall* if
some panel has all six rows assigned the same color.

A slide copies the color of an occupied row into a blank and
simultaneously erases the donor. Throughout the proof we preserve
liveness and never turn a nonwall into a wall. Call a move with
these properties *safe*.

**Augmentation lemma.** If there is a blank or a wall, one can
start at a blank or erase one row on a wall panel, make zero or
more slides, and fill the moving blank. Every move is safe.

Erasing a panel row destroys its wall. Indeed its color is forced
on the omitted port, and cannot occur on either row there. Thus
each augmentation strictly decreases

$$\text{number of blanks}+\text{number of walls}.$$

Starting with $k$ blanks, each augmentation ends with at most as
many blanks as it started with, and needs at most $k+1$ at any
time. Without initial walls, $k$ suffices. Starting with all rows
blank proves the theorem, even with the extra conclusion that the
final coloring has no walls.

## Local facts

A clique *vetoes* a color at a row if assigning it there would
leave no legal permutation or create a wall. A row is *free* at
that clique if no color is vetoed there. A port is *mobile* if
two legal permutations give it different colors.

**One veto.** Each clique vetoes at most one color at a row, even
at a blank. A fixed legal permutation rules out at most one.
If a new wall could be made, five other rows of a panel already
have one color $a$. Call the sixth row the exception. The omitted
port must take $a$, since each of the other three ports sees $a$.
Any change at the exception is legal. In fact, even two exceptions
among the six entries leave a permutation of the three remaining
colors, since two forbidden assignments exclude at most four of
the six permutations. Overlapping panels agree on at least four
rows, so only $a$ could complete a wall at the exception.

At such a panel the five matching rows are free. Changing one
still leaves at most two exceptions. A new wall through it would
have to be of color $a$ by overlap, and the row already has that
color. All three panel ports are mobile with at most one exception,
since at most two of the six permutations are excluded and at
most two give a specified port a specified color.

**Transfer.** Suppose a port $i$ is fixed to $a$ and $j$ is mobile.
We can give $j$ color $a$ if we ignore the rows at $j$.

To see this, replace the available list at $j$ by $\{a\}$. If
Hall's condition fails, deleting $j$ from a deficient set leaves
a set $U$ whose original lists have union of size $|U|$ containing
$a$, by the old matching. Hence $i\in U$. Every original list has
size at least two. If $|U|=2$, the two ports could exchange
colors. If $|U|=3$, the remaining port $j$ was fixed. Both are
impossible.

Thus each mobile port sees every fixed color. There are at least
two mobile ports. From each port draw an arrow to another port
whose color it can use. Rotating around a directed cycle proves
the assertion.

**A useful consequence.** A row colored $a$ on a mobile port is
free if some port is fixed to $a$. Mobility rules out a failure of
liveness. If the row were the exception on a panel with five
matches, the only fixed port would be the omitted one and the
matching color would be $a$, contradicting that it is an exception.

## Search from all starts

Fix the initial live coloring. Let $R$ consist of its blanks and
all rows on its monochromatic panels. Each search starts afresh
from this same coloring, with one member of $R$ erased if necessary.
Suppose no search succeeds.

At every reachable moving blank $x$, all four colors must be
vetoed. Hence it meets four cliques and they veto distinct colors.
In particular, the original wall panels of distinct cliques are
disjoint. Otherwise erasing a shared row would make two cliques
veto its old color. With $w$ initial walls we have

$$|R|\ge 6w.$$

Call two ports *twins* if all four of their entries initially
have the same color. For the search we use slides issued by a
clique $Q$ vetoing the copied color at $x$. We require the donor
to meet $Q$ on a port that was not initially a twin there.
At every other clique the copied color passes the test at $x$
by distinctness of vetoes. Erasing the donor only relaxes the
constraints. Thus safety need only be checked at $Q$.

Here is the observation that lets us count the branches together.

**Sharing lemma.** Suppose we slide from $x$ to $y$, copying $a$,
at the request of $Q$. Let $P\ne Q$ be a nonwall containing $y$.
Suppose $P$ agrees with an earlier live board off $x$, and $x$,
if present, is blank now. If $y$ was free on a mobile port of that
earlier board, then the new blank $y$ is free at $P$.

Indeed, the old permutations still work before the slide. If $x$
is present, it must face a veto at $P$. It cannot be a wall veto.
In that case the only port outside the five matches and the
exception is fixed, so the mobile row $y$ is a match. The veto
would be $a$, already vetoed by $Q$. Hence the port of $x$ is
fixed to a color different from $a$. All old permutations survive
the slide, so $y$ remains mobile. Nor can $y$ now complete a wall.
If the panel contains $x$, its color is $a$, so filling $x$ before
erasing $y$ would already have made a wall at $P$. If it omits
$x$, that option was already ruled out by freedom at $y$ on the
earlier board. This proves the lemma.

Consequently at an initial nonwall **no twin can ever be visited**.
With both doubles intact, their port colors can be interchanged,
and each row there is free since its mate has its own color.
Such a row cannot be a start, since erasing a free row at a
nonwall leaves it free there. At the first visit by slide, the
issuing clique is different by our rule. Apply the sharing lemma
to the board immediately before the slide. The new blank would
be free, a contradiction.

## The first visit to a clique

Let $S$ consist of all rows reached by these searches, including
the starts. At each initial nonwall $Q$ meeting $S$, choose a
shortest search reaching any row $x$ of $Q$. Only $x$ can differ
from its initial value there, and it is blank. We select *exits*
$E_Q$ to which we can slide from $x$. Each is initially free on
a mobile port, and we claim

$$|S\cap N(Q)|\le 4|E_Q|,$$

where $N(Q)$ denotes the eight incident rows.

* If filling $x$ can make a wall of color $a$, use its mate as
  the sole exit. Copying $a$ and erasing the mate merely exchanges
  the two entries on one port. The initial board also had five
  matches and an exception at $x$, since it was not a wall.
  The mate was therefore free and mobile, and its port was not a
  twin. The other two panel ports were twins, leaving at most
  four reachable rows.
* Otherwise the port of $x$ is fixed to the vetoed color $a$.
  It was already fixed initially. Take every single occurrence of
  $a$ on an initially mobile port, meaning that its mate is not
  $a$. These rows are free by the transfer argument. Each gives
  a slide by transferring $a$ to its port. No new wall can appear
  since the mate of $x$ cannot have color $a$.
  With two fixed ports each mobile port sees both fixed colors,
  giving two exits. With one fixed port all three other ports
  see $a$. At least two exits suffice. With just one, the other
  two ports are twins, and zero exits would be an initial wall.

No exit belongs to $R$, since erasing it at the start would
leave it free at the issuing clique. And **no two cliques share an
exit**. If $Q$ and $P$ share $y$, use the earlier first visit,
say at $Q$, breaking ties arbitrarily. Slide to $y$. Before this
slide $P$ still agrees with its initial board except possibly at
the current blank. Apply the sharing lemma using the initial board
at $P$. Again the new blank would be free.

Each reached row meets four cliques. Charge eight rows in full
at each initial wall. At every other clique use the exit bound.
Then

$$4|S|\le 8w+4\sum_Q |E_Q|\le 8w+4(|S|-|R|).$$

Hence $|R|\le 2w$. Together with $|R|\ge 6w$ this forces $w=0$
and $R=\varnothing$, contrary to our starting assumption. This
proves the augmentation lemma. $\square$

## What this settles

The [earlier count](RAINBOW.md) allowed a search to end at a wall.
The new count pays for a wall by starting six searches there.
The [surviving support](WALL_KEMPE.md) need not belong to the
particular chain we first chose. Each clique uses its own first visit,
and the sharing lemma makes those choices compatible in the count.

For a prescribed clique coloring with $k$ rainbow rows, assign a
missing color to every other row. The [width equivalence](WIDTH.md)
turns the low moves into switches with at most $k+1$ rainbow rows
and at most $k+2$ rows without a common available color across a
switch. For one rainbow this gives **two blanks and three exceptional
rows** at every order. Whether **one blank and two exceptional rows**
always suffice remains open. [The coloring argument now extends to edges among lows](LOW_SLIDES.md)
when every high component is a four-clique. Other high clique sizes
are allowed in the general conjecture.

## Verification

The Lean files use the namespace `Reopen.Door.Clear`.

* [ClearSlide.lean](../proofs/bk9-core/ClearSlide.lean) proves
  `singleBan`, `distinct`, `staysFree` and `Run.protect`.
* [ClearExit.lean](../proofs/bk9-core/ClearExit.lean) proves
  `hardExit`, `nearExit`, `price` and `takeExit`.
* [ClearCount.lean](../proofs/bk9-core/ClearCount.lean) proves
  `cost`, `supply` and `augment`.
* [ClearRepair.lean](../proofs/bk9-core/ClearRepair.lean) proves
  `complete`, `colorable` and `repair`.
* [ClearGraph.lean](../proofs/bk9-core/ClearGraph.lean) proves
  `independentLowFour` directly for Mathlib's `SimpleGraph`, including
  the construction of the network from the hypotheses of the theorem.

From `proofs/bk9-core` with the pinned Mathlib cache available, run
`lake env bash verify-clear.sh`. Add `--replay` to export the four
main theorems and recheck them with Lean's kernel, Lean4Lean and
Nanoda. The [verification script](../proofs/bk9-core/verify-clear.sh)
builds the research modules in a fresh directory.
