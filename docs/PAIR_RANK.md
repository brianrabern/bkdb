# Repeated colors and the rank-two obstruction

This continues [Two bits](TWO_BITS.md) in the independent-low case
of [Conjecture 12.1](HIGH_CLIQUES.md). The highs form disjoint
four-cliques. A low sees one port in each of four distinct cliques.
A port sees at most two lows. We call the four cliques the support
of the low. We need permutations of the colors on the cliques so
that every low sees a repeated color. We color the lows last.

**Results at every order.** After the extensions in §1, a counterexample
must have a positive maximum shortfall in the two-bit test. Every
maximizing set of lows must have incidence rank at least **three**.
Moreover, even at arbitrarily large rank, no violating set can have
its cliques paired so that every support is the union of two pairs.
Here the pairing need only work on the proposed witness.

Section 7 also gives a stronger rank test at every order, with a
third option for forcing equal colors.

The rank-two statement is about a **maximum** shortfall, not every
local violation of the old test. A maximum can have rank two and
still admit a coloring. The freedom to choose which equations to
solve *after* coloring the second bit is important.

## 1. Removing two cliques

Discard duplicate lows and apply [the six-low extension](TWO_BITS.md#4-removing-repeated-rows)
whenever six lows have the same support. Also apply the following rule
repeatedly. Remove the two cliques and all lows touching either of them.
Any coloring of the remaining system extends.

**Pair lemma.** The rule is valid if two cliques share at least seven
lows. It is also valid if they share six and the partitions of these
six lows by port on the two sides coincide.

*Proof.* A shared low forbids at most one unordered pair of distinct
colors at its two ports, namely the two colors missing from its two
outside neighbors if they differ. Equal colors always work. A low
touching just one clique forbids at most one color at that port.
We may add prohibitions to fill unused places up to the stated bounds.

With eight shared lows the bipartite multigraph on the two sets of
ports is 2-regular. Alternating on the even cycles gives two perfect
matchings. Identify the ports of one matching and give them the same
random permutation. The remaining four edges each fail with probability
at most $1/6$.

With six aligned lows the multiplicities are $2,2,1,1$ or $2,2,2,0$.
In the first case identify all corresponding ports. Each single has
at least two permitted colors after both exterior restrictions, so
we can give the singles distinct colors and fill the doubles.
In the second case each unused port has at least two choices.
If their lists intersect, use a common color and align all three
doubles. Otherwise there are four different unordered pairs available
on the unused ports. Choose one avoiding the two prohibitions of a
specified double, reverse it on that double and align the rest.

With seven shared lows add a dummy edge between the degree-one ports
to get two perfect matchings. Identify positions along the matching
without the dummy. The other three actual edges form a partial
permutation. A common permutation has 24 choices. The two single
prohibitions cost six each and the three remaining edges cost at
most four each. Failure requires the five forbidden events to be
**pairwise disjoint** and of full size. In particular no remaining
edge is a loop on the identified positions.

Write $p,q$ for the positions at the left and right ends of the dummy.
For a forbidden pair on a remaining edge to be disjoint from a single
prohibition at position $p$, it must omit the prohibited color if
incident to $p$, and contain it otherwise. This follows by completing
a partial permutation.

* If $p=q$, the prohibited colors are different, say 0 on the left
  and 1 on the right. The other three positions form a directed
  triangle, all of whose edges must forbid 01. Switch the roles of
  the two matchings on these three positions. Unless we already have
  a coloring, this shows that all six edges there forbid 01.
  Number the triangle $1\to2\to3\to1$, with position 0 isolated.
  Take the left colors in order to be $(1,0,2,3)$ and the right
  colors $(2,0,3,1)$ or $(3,0,2,1)$. Both work on the six-cycle.
  At most one fails on the isolated matching edge.
* If $p\ne q$, the single prohibitions have the same color, say 0.
  No remaining edge can meet just one of $p,q$. Hence there is an
  edge from $q$ to $p$, and the two other remaining edges forbid
  pairs containing 0. Give both ends of the edge from $q$ to $p$
  color 0. Give the dummy ends a common nonzero color. At most
  two of its three possibilities are excluded by the matching
  edges at $p,q$. Align the other two positions.

This proves the pair lemma. □

**Why six needs care.** Suppose the shared edges form a four-cycle
on the first two ports of each clique and two isolated edges on the
last two ports. Forbid 0 on the last two left ports, 1 on the last
two right ports, and 01 on every edge of the four-cycle. No extension
exists. This is a boundary condition, not a counterexample to the
coloring conjecture.

## 2. Local rank and the shortfall

Use the binary matrices of [the rank test](TWO_BITS.md#1-the-rank-test).
$T$ records the support, and $B_J$ adds two port bits per clique
in $J$. The clique set is $I$. For a set $X$ of lows write
$r=\operatorname{rank}T[X]$, $q=\operatorname{rank}B_J[X]$,
$s=|I\setminus J|$, $k=q+s$. Put
$$\delta=\max_{X,J}(|X|-r-k).$$
The empty set with $J=I$ gives zero. If $\delta=0$ the previous
theorem colors the graph.

We use two elementary rank estimates. Count the omitted cliques
in each estimate only among the columns used for it.

1. On $t=1,2,3,4,5$ distinct rows with the same support, rank plus
   omissions costs at least $1,2,3,3,4$, respectively. Denote these
   bounds by $p(t)$. With no omission the rows are distinct with a
   constant one coordinate. A rank $q$ allows at most $2^{q-1}$ of
   them. With an omission, any retained clique sees at least
   $\lceil t/2\rceil$ distinct ports, supplying at least this much
   rank for $t\le5$ (three different port labels are affinely
   independent). Omitting all four costs four by itself.
2. A pair of cliques meeting the same $d>0$ rows of $X$ has $d\le6$
   by §1. Write $h$ for the rank of their own columns on these rows
   and $u$ for their number of omissions. Then
   $$d-h\le2+2u,\qquad d-h=2+2u\ \Longrightarrow\ u=0.$$
   Indeed $h\ge1$ and $h\ge\lceil d/2\rceil$ if either is retained.
   For $d=6$ and both retained, $h\ge4$. Each clique contributes a
   three-dimensional space. If they gave the same space, two rows
   would agree at one port exactly when they agree at the other,
   since equality of two coordinates on the whole space detects
   equality of port labels. The partitions would coincide, so §1
   would have removed the pair. In particular, at six rows
   $h+u\ge4$ unless both cliques are omitted.

## 3. A paired witness is impossible

Suppose the cliques meeting $X$ can be partitioned into pairs such
that every support in $X$ consists of two pairs. Regard the pairs
as vertices of a multigraph with the lows of $X$ as edges. The
ranks add across components, so consider one connected component
with $v$ vertices. Its incidence rank is $v-1$, by a spanning tree
and the zero sum of the columns. Ignore omissions outside it.

Take a basis of the row dependencies of $B_J[X]$ in systematic
form. Thus there is a set $P$ of pivot lows, $|P|=|X|-q$, and for
each $x\in P$ a dependency $D_x$ whose only pivot is $x$.
At vertex $i$ let $d_i,h_i,u_i$ be as in §2. The projections of
the dependencies onto the incident edges have dimension at most
$d_i-h_i$. The projections of the incident pivot dependencies
are independent. Consequently
$$2|P|\le\sum_i(d_i-h_i)\le2v+2s.$$
A violation would require $|P|\ge v+s$, so equality holds everywhere.

All cliques are now retained, and every vertex has two incident
pivots. At each vertex, its two pivot dependencies span the
projected space. Any other pivot dependency projects to zero
there because it vanishes on those two pivots. Thus $D_x$ consists
entirely of edges parallel to $x$.

Every nonzero dependency supported on parallel edges has weight
at least four. The constant column forces even weight and duplicate
rows were discarded. Consider the two pivots at one vertex. If
they have different other ends their dependencies need eight
incident edges, but there are at most six. If parallel, both
dependencies lie among at most five rows of one support. Two
subsets of size at least four of a five-set differ in at most
two places. Their symmetric difference is a nonzero dependency,
a contradiction. This proves $|X|\le r+k$.

In particular a violating set must have at least three distinct
nonzero incidence columns of odd multiplicity. Otherwise pair
equal columns, using that the sum of the odd-multiplicity columns
is zero and one or two distinct nonzero columns cannot sum to zero.

## 4. What a rank-two violation looks like

There is no rank-one violation by §2(1). At rank two there are
at most three supports. If there are three, they sum to zero.
The four-cliques occur in two supports each, and counting gives
two cliques for each pair of supports. Section 3 applies. It also
applies to two supports meeting in zero or two cliques.

If two supports meet in three cliques, any two common cliques
give $|X|\le6$. At six, §2(2) gives $k\ge4$ unless both are
omitted, in which case $q\ge r=2$ already suffices. At five,
$k\ge3$ since either there is an omission or the five rows are
distinct nonzero vectors. At four or fewer, $k\ge2$ suffices.

This leaves two supports meeting in just one clique $c$. Let their
sizes in rows be $x\ge y$ and let $u,v$ be the ranks plus omissions
of the two exclusive triples of cliques. We have
$$x+y\le8,\quad x,y\le5,\quad 2u\ge x,\quad 2v\ge y,$$
by the two uses per port. In the last two inequalities either an
exclusive clique is retained or all three are omitted. Moreover
$$k\ge p(x)+v,\qquad k\ge p(y)+u.$$
For the first inequality project onto the $x$ rows. The second
exclusive triple vanishes there and contributes its rank in the
kernel of the projection. Its omissions are disjoint from those
counted in $p(x)$. The other inequality is symmetric.

Substitution leaves just
$$x=y=4,\qquad u=v=2,\qquad k=5$$
if $k+2<x+y$. Indeed for $x\le3$ use $p(x)=x$ and $y\le3$.
For $x=5$ use $p(x)=4$ and $y\le3$. For $x=4$ the same argument
leaves $y=4$ and forces the equalities.

Each exclusive triple is fully retained, since one retained
clique alone costs at least two ranks. Its rank-two space includes
the constant column, so there are at most two different row
patterns on the triple. There must be exactly two, each occurring
twice, by the two-use bound. Thus we have four pairs of rows,
called twins below. The two rows of each pair agree off $c$ and
read distinct ports at $c$. The eight contacts exhaust $c$.

## 5. Protecting the exterior

Here is the reason for maximizing the shortfall. Put $N$ equal to
the total number of rows. Choose one of the two port-bit columns
at every clique to accompany $T$ in a matrix $W$. We may choose
these columns and split **$N-\delta$ rows** into an independent
set in $W$ and an independent set in $T$. In the [row and column
argument](TWO_BITS.md#3-choosing-the-columns-and-the-rows) use
$d=s+\delta$ in the row step and $d=|I|-N+\delta$ in the column
step. No larger split is possible, by counting on a maximizing $X$.

For any maximizing $X,J$, the part of that split inside $X$ has
size at most $r+k$, since $W[X]$ has rank at most $q+s$. The
part outside has size at most $N-|X|$. The sum of these bounds
is $N-\delta$. Consequently **all exterior rows are assigned**,
and the two parts inside are bases of their respective row spaces
on $X$. In each matrix the assigned exterior rows are independent
modulo the entire row space on $X$. This lets us change which
equations are used inside.

Suppose now that $X$ has rank two. We are in §4 and $W[X]$ has
rank five. Delete the extra bit column of $c$ from $W$, obtaining
$W'$. On $X$ the remaining columns are constant on each twin pair.
Their rank is at most four, hence exactly four. The deleted column
is zero outside $X$, and independent of the other columns on $X$.
Thus the rank on $X$ together with the assigned exterior rows
falls by exactly one as well. The assigned exterior rows are still
independent modulo $W'[X]$.

**Choose the second bit at $c$ afresh.** On its four ports draw one
edge per twin pair. This is a loopless 2-regular multigraph, hence
a four-cycle or two double edges. In either case choose a bit
separating the ends of every edge. It has two zeros and two ones.
Complete it to a bijective labeling with a first bit. Only the
eight rows of $X$ see this change.

As in the previous proof use colors
$$(a+u_i+v_i b,\ b+t_i),$$
where $b$ is the selected bit and we set $v_c=0$. First solve for
$t$ to make the second bit odd on the exterior rows assigned to
$T$. **Exactly one twin in each pair now needs help.** Their
second parities differ since just one port bit differs and their
translations are the same. The four rows still needing help are
independent in $W'[X]$, as its columns span all functions constant
on the four pairs. Together with the exterior rows assigned to
$W$ they are therefore independent in $W'$. Solve for $u,v$ to
make their first bit odd. All rows now have a missing color. □

The exterior argument also works for several blocks of this form
on disjoint clique sets when their union is a maximizing witness
and the rank bounds add. The columns deleted at the private
cliques are then independent modulo the remaining columns, by
restriction to each block. One may choose the second bits in all
the blocks at once.

## 6. A further repair using equal colors

After fixing $t$, only a row split two and two by its second bit
can still be rainbow. At such a row it suffices to impose either
of two equations, one for each pair with equal second bit.
For ports $(a,b)$ at $i$ and $(a',b')$ at $j$ the equation is
$$u_i+v_i b+u_j+v_j b'=a+a'.$$
Any consistent choice works. One can keep the exterior first-bit
equations and try these alternatives by elimination. This also
accepts dependent equations with the correct right side. The
greedy implementation does not prove that the choices always
exist.

For example index eight cliques by the binary triples, written
as integers 0 through 7. For $k=0,1,2,3$ use normal vectors
$1,2,4,7$, respectively. On each of the two affine planes with
that normal, take one low reading port $k$ throughout the plane,
and one reading the port obtained by toggling the last bit of $k$.
Each port has two uses. The sixteen rows have $r=4,b=10$, so even
the full-column version of the old rank test falls short by two.
The solver uses equal colors here. The displayed labeling itself
also gives an immediate coloring by using the port numbers as colors.

## 7. A third option in the rank test

There is also a way to *guarantee* a consistent set of equalities
without trying right sides. It works simultaneously on any number
of rows. Here $T$ is the incidence matrix on **all remaining lows**.
Let $K=\ker T$ on clique coordinates. For two cliques $i,j$ write
$$d_{ij}:K\to\mathbb F_2,\qquad z\mapsto z_i+z_j.$$
Each low offers the six differences on its four cliques. Write
$h(X)$ for the dimension spanned by all differences offered by
rows of $X$. This uses the same $K$ for every $X$. Equivalently,
take the rank increase when the corresponding pair vectors
$e_i+e_j$ are adjoined to the rows of the full $T$.

**Shift theorem.** The graph is four-colorable if, for all $X,J$,
$$\boxed{|X|\le r(X)+q_J(X)+|I\setminus J|+h(X).}$$
In particular the previous numerical sufficient condition improves to
$$2|X|\le3r(X)+b(X)+1+2h(X)$$
for every $X$, by the same two inequalities on $q_J$ as before.

*Proof.* First suppose we have split the rows into three sets.
The first two are independent in $W$ and $T$, respectively.
On the third we have chosen one difference per row, independent
as functionals on $K$. Solve the two parity systems as before.
At each remaining low read the current two-bit difference of the
two chosen port colors. In each coordinate separately prescribe
these values for the chosen functionals. Independence gives two
solutions $z,z'$ in $K$.

Translate the four colors at each clique $i$ by $(z_i,z'_i)$.
The four colors remain distinct and the parity of each coordinate
at **every** low is unchanged. At each low in the third set the
two chosen colors now agree. This completes the coloring.

To obtain the split, repeat the [two selections in the rank test](TWO_BITS.md#3-choosing-the-columns-and-the-rows).
In the row step, alongside the two row options in separate spaces
offer all six difference vectors in a third space. Their contribution
to the rank of a collection is exactly $h(X)$. Thus the same partial
representative argument gives at least $N-s$ independent choices
when the wide block is $B_J$.

For clarity, the formal matrix for the column step now has row $x$
equal to
$$\left(z_x B_J[x],\ T[x],\ \sum_{e\text{ offered at }x} w_{xe}d_e\right),$$
where the $z_x,w_{xe}$ are distinct indeterminates and the differences
are written in any fixed coordinates on $K^*$. By multilinearity
in the rows, each minor expands with a separate monomial for each
choice of a block and, in the third block, a difference at each
selected row. The unscaled second block is identified by absence
of any indeterminate at that row. A coefficient is nonzero precisely
when the selected rows give a nonsingular minor on those columns.
This is the same rank identity as before, now for three sets.
Only the first block depends on $J$. Hence the column step keeps one
bit column per clique and gives a full split. □

For one leftover row it suffices that some even-incidence set of
cliques separates two of its neighbors. For many rows one needs
independence of the selected differences. On a connected system of
$m$ cliques the full set of differences has rank $m-1-r(T)$,
since its common kernel in $K$ consists of the constant functions.
In particular this method supplies no extra rank when $T$ already
has rank $m-1$.

## Verification and scope

[PairCover.lean](../proofs/bk9-core/PairCover.lean) checks the
normalized seven-edge alternatives, the two escapes and the small
list choices for six. In the seven-edge check the left missing
position is 0, the right one is 0 or 1, and the left prohibition
is 0. Up to interchanging positions 2 and 3 and reversing the
triangle, the other three targets in order are $(2,3,1)$,
$(0,3,2)$ or $(2,3,0)$ when there is no loop.

[PairRank.lean](../proofs/bk9-core/PairRank.lean) checks the local
inequalities, the systematic pivot argument from its finite
incidence hypotheses, the numerical two-support reduction, and
the adaptive and repeated-color constructions on port data.
The rank interpretation, the graph reductions and the passage
from rank to solvability remain on paper. The earlier
[representative theorem](../proofs/bk9-core/RankChoice.lean)
allows the slack used in §5.

[ParityShift.lean](../proofs/bk9-core/ParityShift.lean) checks the
three-set coloring theorem given solvability, the simultaneous
translations and the single-row test. The three-block determinant
and rank argument is on paper.

From `proofs/bk9-core` run

    work=$(mktemp -d)
    lake env lean -DwarningAsError=true -o "$work/TwoBit.olean" TwoBit.lean
    lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DwarningAsError=true PairRank.lean' bash "$work"
    lake env lean -DwarningAsError=true PairCover.lean
    lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DwarningAsError=true ParityShift.lean' bash "$work"

From the repository root run

    python3 research/blockers/pair_rank.py
    python3 research/blockers/parity_shift.py
    python3 research/blockers/two_bits.py

[The new script](../research/blockers/pair_rank.py) constructs
colorings and checks the permutations and all contacts. Its tests
include the previous six-clique obstruction, all 90 ordered lists
of four unordered twin pairs using each central port twice, the
cube above, and the failed six-edge boundary. They are independent
checks of examples. The proofs do not rely on the Python runs.

[The translation solver](../research/blockers/parity_shift.py) uses
the labeling supplied by the earlier packing algorithm and chooses
independent representatives for all three jobs. It checks each
assigned parity and equality as well as the final coloring. It
certifies the twin example with one equality and the cube with two.
A failed run on a fixed labeling is inconclusive.

**Open.** A maximum witness of rank at least three can have unpaired
cliques. We lack an argument that the equal-color equations in §6
can always be chosen consistently there. The unrestricted
independent-low case and Conjecture 12.1 remain open.
