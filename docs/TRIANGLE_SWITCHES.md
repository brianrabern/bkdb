# Breaking one of the three paths

Take a coloring with just one rainbow row $r$ in the
[triangle problem](TRIANGLE_EXCHANGES.md). Each triangle has three ports
colored 0, 1, 2 in some order. A row takes one port from each of three
different triangles. Our aim is to make every row use at most two colors.
Each port occurs in at most two rows unless specified otherwise.

**Result through five triangles.** From *any* such coloring, at most three
component swaps suffice. All rows other than $r$ stay good throughout.
Three swaps are sometimes necessary. This is a finite computation.

**At every order** there is an exact test for repairing two rainbow rows
at once, and a way to use it at each triangle of $r$. The tests are
[proved in Lean](../proofs/bk9-core/TripleSwitch.lean). We do not know
whether a sequence of component swaps always works. Conjecture 12.1
remains open.

The [two-row cut argument](TRIANGLE_CUTS.md) now settles this at every
order when the retained system splits recursively across at most two rows.
It also shows why one cannot prescribe which pair to repair.

[Counting fixed ports](TRIANGLE_PINS.md) extends the three-swap check
through six triangles. In a trapped system on eight or more triangles,
some triangle must have every port change color relative to the defect
over the reachable colorings.

## Two defects

Fix color 2 for the moment. Draw the graph $H$ on triangles by joining
the two non-2 entries of each **good** row containing exactly one 2.
Those entries have the same color. Swapping 0 and 1 on any union of
components preserves every good row. Conversely every change preserving
those rows and the positions of 2 is such a swap. Thus the freedom in
this family of colorings is exactly one bit per component.

**Two repairs.** Suppose at most two rows are rainbow. They can all be
repaired with 2 fixed if and only if, in each rainbow row, the two
non-2 entries belong to different components of $H$.

*Proof.* Give each component a bit indicating whether to swap there.
Each rainbow row wants its two components to have opposite bits. A loop
is impossible. With at most two edges and no loops we can always assign
the bits, even if the edges are parallel. □

This needs no occurrence bound. In an uncolorable system with two
defects, for each fixed color at least one defect must already have a
path consisting entirely of good rows. Thus one defect has such paths
for at least two of the three colors.

For any number of defects the corresponding condition is that the graph
of opposite-bit requirements on the components be bipartite. Equivalently,
give the original links sign 0 and the defect links sign 1. No closed
walk may have odd sign sum. This is the signed version of the earlier
cycle test. See `signs_iff`, `flip_iff` and `repair_iff`.

## Moving the fixed color

Return to a single defect $r$. Let $W$ be its triangle contributing 2.
Try moving 2 to one of the two other ports of $W$ by a transposition,
called a *turn* below.

**Safe choice.** We can choose the new port so that every row through
the old port is good after the turn. Indeed $r$ is repaired either way.
There is at most one other row through that port, and its other entries
can forbid at most one of the two choices. Only the new port can now
give trouble, so there are at most two new defects.

Write $H'$ for the good-row graph fixing 2 after a safe turn. Each new
defect has its 2 at $W$ and its two remaining entries outside $W$.

**Rerouting.** In an uncolorable system, for every safe turn, at least
one new defect has its outside pair joined in $H'$. This path uses
neither $r$ nor any new defect. In fact $r$ has no 2 after the turn,
and the assertion follows immediately from two repairs. See `safe_turn`,
`new_defect` and `reroute`.

**Breaking a path before the turn.** Suppose instead we want to stay
among the old colorings with only $r$ in doubt until the last step.
Rename the new port's initial color 0. Use $H\cup H'$ in the two-repair
test. If every new outside pair is separated in this union, choose the
component bits there. Apply them to the original coloring. All old good
rows survive, and exchanging the colors at the two specified ports of
$W$ now solves the system.

Why does this break a path? Just before the last exchange, let $a$ be
the color at the untouched port of $W$. There is no link at $W$ in
the graph fixing $a$. Such a link would use one of the exchanged
ports in an agreeing pair with singleton $a$, and the last exchange
would spoil its row. So either $r$ has already been repaired or an
endpoint of one of its three required paths is isolated.
See `trial_iff`, `isolates` and `break_path`.

The union test is exact for this order of operations. A swap vector
must be constant on both sets of good links and must separate
the required outside pairs. Testing $H'$ alone allows us to drop links
that disappear in the turn and can therefore be easier.

There is a quantitative consequence for a finite system. Of the original
$2^{k(H)}$ component choices, either none allows this last exchange or
at least **one eighth** do. Indeed the move adds at most three bit
equations, one from the other use of the old port and two from the new
port. Rows missing both ports are unchanged, and $r$ gives no equation
after the move. Each consistent new equation costs at most one free bit.
This count is a paper argument.

## Three examples

A string such as `A0B1C2` denotes a row. Initially port $i$ of every
triangle has color $i$. The first row is the unique defect. Each list
below satisfies the two-use condition.

### Six triangles. How an extra coloring helps

    A0B1C2 C0A0D1 C1B1E0 A2B2D2 C0D0E1 A1E1C2 B0E0A2 A1B0C1 B2D2F0

The next three rows give all three paths, each of length one. No change
of the permutation at a single triangle solves the system. Exchanging
0 and 2 at C creates two defects, in rows `C0A0D1` and `C0D0E1`.
Both outside pairs use D. With 2 fixed, D is isolated in both graphs.

First exchange 0 and 1 at D. Now the graph fixing 1 has no link at C.
Exchange 0 and 2 at C to finish.

### Four triangles. Why we must be able to change the fixed color

    A0B1C2 D0A2C2 C1A0D0 B2D1A2 A1C0B0 B2C0D2 C1D1B0 A1B1D2

For each color $z$, none of the 150 solutions keeps the positions of
$z$ everywhere outside its own triangle of the defect. So all six
endpoint turns fail even if we allow arbitrary switches fixing $z$
afterwards. Yet swapping 0 and 1 at C and then 1 and 2 at B works.
The second swap leaves 0 fixed.

### Five triangles. Three steps really are needed

    A0B1C2 A0B1C1 A1B0C0 A2B2C1 A1C2D1 A2B0D0 B2D2E0 C0D0E1

Swap 1 and 2 at A, then 0 and 1 on A, B, C together, then 1 and 2 at A again.
The successive colorings in triangle order are

    012 012 012 012 012
    021 012 012 012 012
    120 102 102 012 012
    210 102 102 012 012

Even allowing a swap on any union of components at each step, there is
no two-step solution keeping every other row good. Of the $3(2^5-1)$
possible nonempty first swaps on arbitrary subsets, none solves the
system and 17 preserve all the other rows. Trying every second swap
from these 17 states gives no solution.

## Checking all systems through five triangles

Pad with unused triangles, rename triangles and number ports by their
initial colors. The defect is now `A0B1C2`. Repeated copies of a good row
can be discarded. There are $\binom53(27-6)=210$ possible initial good
rows. Each system contains at most nine of them by the occurrence bound.

The [search](../research/blockers/triangle_orbits.cpp) starts with just
the defect. At each node it finds a sequence of at most three swaps by
breadth-first search, keeping the readings of the defect fixed until the
last step. There are at most $2^3 6^2=288$ states before this step. It
checks the rows of each intermediate and final coloring directly.

Any extension on which the sequence fails must add a row that becomes
rainbow at some step. Indeed, if all the added rows stay good, none of
their links can cross the boundary of a flipped component at that step.
The component therefore remains a component when those rows are added.
Branch on the first such spoiling row in a fixed order, skipping exhausted
ports and forbidding earlier branches' choices. Induction on the number
of remaining rows proves coverage. The search visited **18,620,969**
nodes, with maximum witness length three. This counts search nodes,
not isomorphism classes. The independent [example checks](../research/blockers/triangle_paths.py)
use direct permutations and subsets.

From the repository root, with assertions enabled, run

    work=$(mktemp -d)
    c++ -std=c++17 -O3 research/blockers/triangle_orbits.cpp -o "$work/check"
    "$work/check"
    python3 research/blockers/triangle_paths.py
    cd proofs/bk9-core
    lake env lean -o "$work/TripleKempe.olean" TripleKempe.lean
    lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean TripleSwitch.lean' _ "$work"

The Lean checks cover the structural lemmas. The examples, the search
and the one-eighth count are separate from the Lean proof.
