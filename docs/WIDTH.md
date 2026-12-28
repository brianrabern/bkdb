# How many branches must stay open?

A long repair can be narrow. In [the layered examples](REOPEN.md)
every solution changes arbitrarily many old agreements, but **one
blank suffices**. On a different family, a square grid, one blank
still suffices, yet **every repair that touches the fewest rows needs
unboundedly many simultaneous blanks**. Even an arbitrarily generous
prescribed allowance for extra changes can fail.

Here is an exact test at every order. It applies to unrestricted
repairs. It also gives an upper bound of
$n/10+O(\sqrt{n\log n})$ blanks for $n$ low rows in the fully occupied
case, **assuming a solution exists**. [One extra blank](ONE_EXTRA_BLANK.md) now gives the
constant bound of two blanks from any one-blank start, with no size or
distance restriction. It also proves existence. The exact width-one
question remains open.

## Rules

The low vertices are independent. Each high component is a four-clique.
Its four vertices are called ports. A low row meets four distinct
cliques, once each. In the fully occupied case each port meets two
rows, so $n$ rows meet $n/2$ cliques. A witness gives a permutation
of the four colors at each clique. A colored row must avoid the colors
it sees. A blank row imposes no restriction.

We start with a live partial coloring, usually with one blank. Live
means there is a witness. In one move erase, fill or recolor one row,
or fill one blank while erasing one other row (a slide). Witnesses
may change at each step. Width is the maximum number of blanks,
including the initial blank. No order or monotonicity is assumed.

## The exact test

For two witnesses $p,r$ let $D(p,r)$ be the set of rows that see all
four colors **between** the two witnesses. These rows have no common
safe color. Write $R(p)=D(p,p)$, the rainbow rows.

**Theorem.** Fix any witnesses for the two endpoint states, each of
which has at most $k$ blanks. A repair of width at most $k$ exists
between them if and only if the witnesses are connected in this graph.

* Keep the witnesses $p$ with $|R(p)|\le k$.
* Join $p,r$ if $|D(p,r)|\le k+1$ and the cliques that change all
  meet one row. A single clique may always change under the same bound.

*Proof.* With one witness fixed, all feasible states within budget
communicate. Fill the blanks that can be filled, recolor as needed,
and make the new blanks last.

For an edge, put a common safe color on every row outside $D(p,r)$.
If at most $k$ rows remain, leave them blank. If there are $k+1$,
each side has at least one of these rows it can color. Keep just
one occupied on each side. If the two choices coincide, recolor it.
Otherwise slide. This realizes the edge, and the fixed-witness
observation joins successive edges.

Conversely, let $x$ be the edited row or the row erased in a slide.
Every other row occupied before the move keeps its color. Change
the cliques missing $x$ one by one to their new permutations. The
old low state still works throughout. Change the cliques meeting $x$
together at the end. Only the old blanks and $x$ can lack a common
safe color at this step. The same argument permits changing witnesses
at a stationary state. □

[JointWidth.lean](../proofs/bk9-core/JointWidth.lean) proves both
directions in `Joint.exactWidth`. In particular, for one blank the
question is connectivity among witnesses with at most one rainbow,
allowing at most **two** rows with no common safe color per step.
The test eliminates all choices of colors on the low rows.

[The one-rainbow argument](RAINBOW.md) now proves that this
connection to a full coloring exists through nine four-cliques and
gives a sufficient condition at every order.

## When the two endpoint permutations suffice

Here is a second test, often smaller. Fix old low colors $f$ off
the initial holes $H$, final colors $g$, and witnesses $p,r$.
Write each row once in its final color, erasing unwritten rows
as necessary. Allow each port to take either its old or final color.

At each clique the permutation $i\mapsto p^{-1}(r(i))$ splits the
ports into cycles. Switching any port forces the entire cycle to
switch, since otherwise two ports receive the same color. Draw
$x\to y$ if writing $g(x)$ forces such a switch (it meets its own
color in $p$), and the switched cycle conflicts with $f(y)$.
Placeholder colors at holes are immaterial.

For a prefix $F$ of the writing order, the necessary blanks are exactly

$$B(F)=(H\cup N^+(F))\setminus F.$$

Indeed, switch just the cycles requested by $F$. The written rows
are safe under the final colors there, and every old row still in
danger is listed in $B(F)$.

**The minimum width for this order is $\max_F |B(F)|$.** When adding
$v$ to $F$, the only old blank that can disappear is $v$. Open the
new blanks first. If this exceeds the budget, open the last one by
sliding into $v$. The empty prefix counts. This proves the assertion
without an extra blank for transitions.

For example, if deleting $b$ rows destroys all directed cycles of
length at least two, put those rows last. Order the rest with each
successor before its predecessor. This costs at most $|H|+b$.
One can reuse the same allowance across strongly connected components
by taking sink components first.

[Frontier.lean](../proofs/bk9-core/Frontier.lean) proves the formula,
its realization and the equivalence `Plan.optimal`. Arbitrary new
permutations or temporary low colors may do better.

## Why the old layers need only one blank

Use [the paired construction](REOPEN.md#start-with-four-cliques).
Erase the row responsible for the defect at $Q$ on either side.
Leave this hole in place until the end. We prove a little more.
On each boundary pair prescribe **one** excluded color different
from its old color. The entire repair can respect these exclusions.

At the base, change the first pair of ones at $P$ one at a time to
a common color $c$ outside 1 and its exclusion. While doing so,
give 1 to the port with the hole, give the changing pair a color
in $\{2,3\}$ different from $c$, give the other central port the
remaining color in $\{2,3\}$, and give 0 to the last port.
Now $P$ can use $2,3,1,0$ and the hole can take 1.

For the induction, choose an exclusion $e$ at each old boundary
pair of color $a$, with $e\ne a$. Prepare each of its three new
cliques to put $e$ at port 0. The clique for $d=e$ is ready.
For $d\ne e$ start with port colors $d,d+1,d+2,d+3$ modulo four.
Change the two lows at port 1, one at a time, to a common color
avoiding $d$, $d+1$ and their prescribed exclusion. Put $e$ at
port 0 and $d$ at port 1. The other two ports see only $d$ and
can split the remaining colors. Now run the inner repair. The
outer cliques can keep these permutations throughout.

The closing cliques on the four copies prescribe just such an
exclusion at each boundary pair. The other copies stay fixed.
[BranchWidth.lean](../proofs/bk9-core/BranchWidth.lean) proves
`deepNarrow` including full occupancy, the two specified defects,
the lower bound $2k+2$ on changed agreements after $k$ layers,
and the one-blank runs from either side.

## The price of keeping changes local

**Grid theorem.** For any $N\ge2$ and $D\ge 2N^2+2$ there are fully
occupied examples with two prescribed repairs disagreeing just at
$x,y$ on one port of $Q$. Start by erasing the offending row on
either side and aim for any full coloring.

* The fewest old agreements one must change is $2N^2+2$. This
  many suffice with at most $N+2$ blanks.
* Every repair with fewer than $N$ blanks must at some instant
  disturb **more than $D$** old agreements. A blank counts as
  disturbed. This holds even if the set disturbed can vary with time.
* There is a repair with only the initial blank.

Thus a width bound independent of order cannot be coupled even to
a bound on disturbance that is an arbitrary function of the minimum
number of changes. The obstruction includes temporary departures
from the starting colors.

### The pieces

Use an $N$ by $N$ square of cliques. Each cell has two outgoing low
rows $H,V$, called wires. Port 0 sees the incoming and outgoing
horizontal wires and port 1 sees the incoming and outgoing vertical
wires. The outgoing wire of a cell is the incoming wire of the next
cell in that direction. The last outgoing wires still exist. At the
top of the first two columns add incoming vertical wires $u,v$.
All other missing inputs are fresh helper rows of color 2. Ports
2 and 3 each see a fresh pair of helpers of colors 0 and 1.
Initially horizontal wires are 0 and vertical wires are 1.

Use the following four cliques as in [the starting piece](REOPEN.md#start-with-four-cliques).
Each digit is a separate helper in the indicated color.

| Clique | Port 0 | Port 1 | Port 2 | Port 3 |
|---|---|---|---|---|
| $Q$ | $xy$ | 00 | 00 | 00 |
| $P$ | $x0$ | $y0$ | $uv$ | 11 |
| $S$ | $xy$ | 22 | 22 | 22 |
| $T$ | $xy$ | 33 | 33 | 33 |

Take $(x,y)=(0,1)$ or $(1,0)$. The only defect is the 0 at $Q$.
At $P$ put 1 on the port of the row colored 0, then 2 on the other
central port, 0 and 3 on the last two. The grid uses $1,0,2,3$.

For each wire forbid 2 and 3 by separate cliques. To forbid $d$,
put the wire with a helper of color 0 on port 0, and a fresh pair
of helpers of color $d$ on each other port. With these helpers fixed,
port 0 must have color $d$. Each outgoing wire on the east or south
edge gets one more such clique forbidding 2. This gives every wire
four contacts, including $u,v$, which each meet $P$ and one cell.

With the helpers fixed, the last two ports in each cell must take
2 and 3, so its horizontal wires all have the same bit and its
vertical wires have the opposite bit. Adjacent cells have the same
phase. In a full solution $Q,S,T$ force $x=y=1$. Now $P$ must
use 1 on port 2. Both $u,v$ must be 0, so **every wire flips**.
Conversely, flipping the wires and putting $x=y=1$ works, with
$P$ using $2,3,1,0$.

### Protecting the helpers

Choose $l$ with $2^{l+1}-1>D+2$. For each helper grow a private tree
of depth $l$. A row of old color $a$ gets three new cliques, one
for each $d\ne a$. Port 0 sees the parent with a fresh mate of color
$a$. Each remaining port sees two new rows of color $d$. Repeat
on all seven new rows of each clique. The unaltered tree works by
putting $d$ on port 0.

In a tree without blanks a parent that changes to $d$ forces $d$
onto another port of its clique for $d$. **Both** children there
must change. Their trees are disjoint. A changed root therefore
costs at least $1+2+\cdots+2^l$ changes at that instant.

Only the leaves still have degree one. Use [eight copies](REOPEN.md#distinct-low-neighborhoods).
The other seven carry the full wire-flipped solution, shifted in
copy $j$ by $\lfloor j/2\rfloor$ modulo four. For each leaf add
three cliques reading its copies $2i,2i+1$ at port $i$. Every low
now has degree four. Use $b+i$ at port $i$, choosing $b$ to avoid
the old leaf color and, if needed, its one new color in the detour
below. All eight contacts at each clique are distinct.

### A row before the move and a column after it

Give each low a single owner cell. A wire belongs to its source,
$u,v$ to their first cells. Wire guards and cell helpers belong to
the corresponding owner, and descendants inherit the owner's cell.
Assign the remaining rows arbitrarily. Call a cell clear if it owns
no blank.

Suppose at most $D$ old agreements are disturbed at a time. In a
clear cell each of its original helpers is unchanged, by the tree
bound. Its outgoing wires are occupied opposite bits. Consecutive
clear cells in a row agree on the horizontal bit, and consecutive
clear cells in a column agree on the vertical bit.

Suppose also that there are fewer than $N$ blanks. At every instant
a whole row of cells is clear and a whole column is clear. Initially
all clear rows have horizontal bit 0. Take a clear row **before**
a move and a clear column **after** it. Their intersection is clear
at both times. Its two outgoing wires stay occupied, so at least one
is unchanged. Since they are opposite, the column has vertical bit
1 after the move. It meets every new clear row, so they all still
have horizontal bit 0.

At a full solution all cells are clear. Now $u$ forces horizontal
bit 1 at the corner, a contradiction. The same tree argument at a
full solution shows that any solution within budget changes at
least the $2N^2+2$ wires.

### Two ways through

For a sweep, erase $v$ and slide the original hole onto $u$,
filling it with 1. Now $P$ is in its final permutation. Take the
cells in row order, left to right. Keep exactly the wires crossing
from processed to unprocessed cells blank, counting $P$ as processed.
At each cell erase the outgoing vertical wire. Slide one blank
incoming wire into the outgoing horizontal wire, filling that input
in its final color. Switch the cell in this step. Fill the other
blank input if present, then fill outgoing wires ending here.
Every cell has a blank input when reached. At a cut there is at
most one vertical crossing per column and at most one horizontal
crossing in total. The temporary erasure costs one more blank.
This gives $N+2$, changing only the wires among old agreements.

For a one-blank detour keep all wires unchanged. Change the two
helpers on the last port of $P$ from 1 to 0. During this change
$P$ can keep its initial permutation. Afterwards it can use
$2,3,0,1$, allowing the hole to take 1.

To prepare a row changing from $a$ to $d$, only its clique for
$d$ needs attention. First prepare and change the two children at
port 1 there from $d$ to $a$, one at a time. During their changes
put $d$ at port 0 and a color outside $\{a,d\}$ at port 1.
Then exchange these two port colors. The parent can now change.
Proceed from the leaves inward. This detour changes exactly
$2^{l+2}-2$ old agreements.

[GridWidth.lean](../proofs/bk9-core/GridWidth.lean) checks the
guard and disjoint-tree bound, the local phase and corner implications,
and the path obstruction (`barrier`) under the stated local and
tree hypotheses. The construction of the network from the pieces
and the two schedules are paper arguments. The [generator and
schedule check](../research/blockers/width.py) checks degrees, defects
and both runs from both sides on sample grids, using symmetry for
the seven fixed copies. It includes $N=2,l=3$, enough for $D=10$.

## A bound without a support restriction

Here is a general bound obtained by changing cliques instead of
following the branches. Given a live one-blank state and **any**
full solution in the fully occupied case, there is a path between
them of width at most

$$\min\{n,\lfloor n/10+9+4\sqrt{n\log(2n)}\rfloor\}.$$

The logarithm is natural. This estimate is intended for large $n$.

Choose witnesses at both ends. At each clique independently pick a
uniform random permutation and an independent uniform priority in
$[0,1]$. From either end switch to the random permutations in order
of increasing priority. The two walks meet. Reverse the second.

For a switch at clique $q$ count rainbows on the rows missing $q$.
All other rows together contribute at most eight to the joint
exceptional set. Condition on priority $t$ at $q$, and put $s=1-t$.
At a row missing $q$, the four contacts are in distinct cliques.
Each independently keeps its endpoint color with probability $s$
and otherwise draws a uniform fresh color.

A row safe at the endpoint has at least one equal pair. If $j$
contacts are refreshed, the untouched positions must be distinct
in color, so cannot contain that pair. For $j=1,2,3,4$ there are
at most $2,5,4,1$ possible subsets respectively. The fresh colors
then complete a rainbow with probability $j!/4^j$. Thus the chance
of a rainbow is at most

$$
\frac{ts^3}{2}+\frac{5t^2s^2}{8}+\frac{3t^3s}{8}+\frac{3t^4}{32}
=\frac1{10}-\frac{(5s^2-1)^2}{160}.
$$

The maximum is attained for a single repeated pair and $s^2=1/5$.
Allowing one possible initial rainbow gives conditional expectation
at most $n/10+1$.

For completeness, expose the priority and permutation of each of the
other $m-1=n/2-1$ cliques in turn. Changing one such pair affects
at most eight indicators, so each increment of the conditional
expectation has conditional mean zero and range of length at most
eight. Its conditional log moment generating function is bounded by
$8\lambda^2$. Indeed, the value and first derivative vanish at zero
and the second derivative is the variance under exponential tilting,
at most 16 by taking squared distance from the midpoint of the range.
Iterating conditional expectations and applying Markov's inequality
gives upper tail at most

$$\inf_{\lambda>0}\exp(8(m-1)\lambda^2-\lambda z)
=\exp(-z^2/(32(m-1)))\le\exp(-z^2/(16n)).$$

Take $z=4\sqrt{n\log(2n)}$. The failure probability is at most
$1/(2n)$ uniformly in $t$, hence also unconditionally. There are
$2m=n$ switches. With positive probability every switch meets the
claimed bound after adding back its eight incident rows. Apply the
exact test above. Erasing everything gives the other bound $n$.

[Tenth.lean](../proofs/bk9-core/Tenth.lean) checks the subset counts
and the polynomial inequality. `Joint.switch` checks the passage
from unaffected rainbows to an edge of the witness graph. The
probabilistic argument is on paper. No part of this estimate gives
existence of the endpoint solution required by [Conjecture 12.1](HIGH_CLIQUES.md).
