# Saving a color

One proof of Brooks' theorem starts by giving two nonadjacent
neighbors of the last vertex the same color. Suppose we have to
do this at many vertices at once. **How much choice of the two
neighbors suffices?**

Here are two answers. The first uses a forest of agreements. The
second uses the freedom to change one entry at a vertex where we
have saved more than one color. Both work at every order. The second
settles a family on which the original [two-bit rank bound](TWO_BITS.md)
has unbounded shortfall. The unrestricted independent-low case of
[Conjecture 12.1](HIGH_CLIQUES.md) remains open.

## 1. Many last vertices

Suppose an initial set of vertices is properly colored for every
setting of some independent binary switches. The remaining vertices
have degree at most $k$, the number of colors. Designate a root in
each remaining component. At each root we have $d>0$ offers. An
offer gives two distinct initially colored neighbors that will agree
if two specified switches have a prescribed difference modulo two.

Draw an edge between the switches for each offer, keeping multiplicities.

**Lemma.** If every nonempty set of $s$ switches spans at most
$d(s-1)$ offers, the graph is $k$-colorable.

*Proof.* We can pick one offer per root so that the chosen edges
form a forest. Indeed, take any $t$ roots. In the graph of their
$dt$ offers, a component with $s$ vertices contributes at most
$d(s-1)$ edges and has forest rank $s-1$. Thus the rank is at least
$t$. Apply Rado's independent representative theorem, proved in
[RankChoice.lean](../proofs/bk9-core/RankChoice.lean). Equivalently
use the binary vectors $e_u-e_v$ of the offers. They are independent
on a forest by deleting leaves, and sum to zero on a cycle.

Set the switches along the forest, starting arbitrarily in each tree.
Color the remaining vertices in decreasing distance from the nearest
root. Each nonroot has a later neighbor. Each root has two neighbors
of the same color. Either way at most $k-1$ colors are excluded. □

For the usual Brooks step take just the two nonadjacent starters,
each free to use either of the same two colors. There is one root and
one offer, and deleting the starters leaves a connected graph.
The general lemma concerns the coloring step. Finding the starters
is a separate matter. The repository also contains
[Landon Rabern's inductive proof](../proofs/bk9-core/BrooksLean/Brooks.lean).

## 2. Four-cliques

The highs form disjoint four-cliques. The lows are independent.
Each low reads one port in each of four distinct cliques. A port
occurs at most twice. A repeated color at each low suffices.

Split each clique into two pairs in any way, marking the pairs 0 and 1.
Give the two ports in pair $b$ the colors $(0,b)$ and $(1,b)$ in
either order. There is one independent switch for each pair.

Only lows reading two ports of each mark can see all four colors.
Call these rows split. Each offers two agreements, one for each mark.
For $b=0,1$ draw the multigraph $H_b$ on the cliques, joining the
two cliques read at mark $b$ by each split row. If the first bits
there are $a,a'$, agreement asks that the switches differ by $a+a'$
modulo two.

**Test.** If every nonempty set of $s$ cliques spans at most $2s-2$
edges in each $H_b$, the graph is four-colorable.

Indeed the offer graph is the disjoint union of the two graphs.
Apply §1 with $d=2$. The proof also works with the exact rank test
on sets of split rows, which can accept more instances. No previously
assigned parity has to be preserved.

**Obstruction.** In an uncolorable instance, for *every* splitting
of the cliques, some $H_b$ has a set of $s\ge2$ vertices spanning
at least $2s-1$ edges. Take a smallest such set. Its minimum internal
degree is three, since removing a vertex of degree at most two would
give a smaller violation. Its maximum degree is four by the two-use
bound. The internal degree sum is at least $4s-2$. At most two vertices
fall short of four.

## 3. The other four contacts

Choose the marks to minimize the total number of split rows. Use
$b$ for the mark in the obstruction. A doubled port here means
a port of mark $b$ used by two split rows. Every vertex of the
obstruction has one.

**Single exchange.** At such a vertex exchange the marks of a doubled
port and either opposite port. The two old rows cease to be split.
Only the two rows at the opposite port can replace them. Both must
do so, by minimality. Each therefore had exactly one entry marked
$b$ before the exchange. In particular all four opposite contacts
are present and none was split.

**Joint exchange.** Suppose opposite ports at distinct such vertices
share a row. Then the two doubled ports have *identical* row sets.

Indeed perform both exchanges. Every row at either doubled port
ceases to be split, including a shared old row, which loses both
entries marked $b$. The shared new row goes from one to three
entries marked $b$. Thus at most two new split rows appear. The
two old pairs must coincide. □

In particular, if one vertex has two doubled ports, its four opposite
contacts are disjoint from those at every other vertex of the
obstruction. Apply the joint exchange with each of its doubled ports.

For $s\ge3$ **all $4s$ opposite contacts are distinct**. The only
remaining possibility would be two internal-degree-three vertices
sharing both rows of a doubled port. Removing both would cost at
most four internal edges, leaving at least $2(s-2)-1$ on the
nonempty remainder. This contradicts minimality.

For $s=2$ there is one harmless exception. If opposite contacts
overlap, both vertices have just three split contacts at mark $b$,
all between them. Two read the very same pair of ports, and the
third reads the two complementary ports. A single agreement satisfies
all three, and neither switch occurs elsewhere. Delete these three
requests and repeat the test on the remaining requests. We can
restore them in reverse order. In this argument the single and joint
exchanges always count **all** split rows of the original minimum.
If a fourth split contact exists there, the second doubled port
already precludes overlap, even if its row was deleted.

Consequently an uncolorable system with $N$ lows has, after these
deletions, a smallest violation with
$$6s-1\le N.$$
The $2s-1$ internal rows are split and the $4s$ other rows have just
one entry of mark $b$. This localizes the remaining problem. Changing
marks can move an obstruction to those other rows.

## 4. When each clique serves at most two groups

**Theorem.** Group the lows so that the lows in a group read the same
four cliques and, in each of them, the same pair of ports. This means
each reading lies in the designated pair, and the port within it can
vary. The pairs come from one partition into two pairs per clique.
If each clique occurs in at most two groups, the graph is four-colorable.

There is no bound on the number of lows in a group or the number of
uses of a port in this theorem. The two groups at a clique may even
read the same pair.

*Proof.* A switch now exchanges the marks of the two entire pairs at
a clique. We shall avoid every split row. Join groups sharing a switch,
and work in a connected component. A single group is immediate.

Choose a leaf $x$ of a spanning tree, with tree neighbor $y$.
Set the four switches read at $x$ so that all four readings are zero.
Root the remaining tree at $y$. Work from the leaves up. At each
group set the switch shared with its parent to make the number of
ones odd. For $y$ use the switch shared with $x$. No switch occurs
at a third group. Thus the only earlier choice we can disturb is at
$x$, and **one change cannot turn four zeros into a two–two split**.
Now color each pair in either order and color the lows last. □

This is the same reason the greedy order in Brooks works. The root
has enough repeated colors to let us finish there. Here one extra
change is allowed at the root.

### A family where a rank bound misses by arbitrarily much

Take $n\ge6$ divisible by three. On $\mathbb Z/n$ draw the cycle
of step one and the $n/3$ triangles of step $n/3$, directing each
factor cyclically. Make a clique for each edge. Its four ports are
indexed by a bit and an endpoint (tail or head). At each vertex
put four lows indexed by $(a,b)\in\{0,1\}^2$. Each reads the ports
at this endpoint with bit $a$ on the two cycle edges and bit $b$ on
the two triangle edges. Thus every port occurs twice. There are
$2n$ cliques and $4n$ distinct lows. No two cliques share more than
four lows. The theorem applies with a group at each vertex.

For the matrices of [Two bits, §1](TWO_BITS.md), the incidence rank
is $n-1$ by connectedness. In $B$ the endpoint columns supply all
$n$ group indicators. The bit columns supply the incidence spaces
of the cycle and the triangles, multiplied by $a$ and $b$ respectively.
These three spaces are independent since $1,a,b$ are independent on
the four rows of a group. Thus
$$r=n-1,\qquad b(X)=n+(n-1)+(n-n/3),\qquad |X|-r-b(X)=2+n/3.$$
This violates even the full-column instance of the original rank
test. It makes no claim about the stronger [translation test](PAIR_RANK.md).

The initial marks given by head and tail split every row. Each group
offers four parallel copies of each of two edges, giving total rank
two for four requests. So even the forest choice fails for these
marks. The freedom to choose the marks in the theorem matters.

## Verification

* [Spare.lean](../proofs/bk9-core/Spare.lean) checks the choice of
  simultaneous binary equations from the edge bound via quotient
  dimension and the earlier representative lemma.
* [SpareBrooks.lean](../proofs/bk9-core/SpareBrooks.lean) checks the
  greedy extension, the many-root theorem and the Brooks pair step
  in finite neighborhood notation.
* [SpareFour.lean](../proofs/bk9-core/SpareFour.lean) proves the
  coloring test and the internal-degree obstruction on port data,
  including the degree cap from the two uses.
* [SpareExchange.lean](../proofs/bk9-core/SpareExchange.lean) checks
  the single and joint exchanges on row sets under local optimality,
  the boundary arithmetic and the final disjoint count. The application
  to a global minimum and the two-vertex deletion argument are on paper.
* [SpareGroups.lean](../proofs/bk9-core/SpareGroups.lean) proves the
  grouped theorem through to `TwoBit.Colorable`. Group readings are
  indexed in the same order. The family and rank computation are on paper.

From `proofs/bk9-core` in a Lake environment with this project's Mathlib:

    work=$(mktemp -d)
    lake env bash -ec '
      export LEAN_PATH="$1:$LEAN_PATH"
      for f in RankChoice TwoBit Spare SpareBrooks SpareFour SpareExchange SpareGroups; do
        lean -DwarningAsError=true -o "$1/$f.olean" "$f.lean"
      done
    ' bash "$work"

From the repository root run `python3 research/blockers/spare.py`.
[The script](../research/blockers/spare.py) checks the permutations
and every low against the input. Its examples include both successes
and failed splits. No proof depends on the samples.
