# Two bits for the independent-low case

**Result.** There is a sufficient condition for four-colorability at
every order, involving the ranks of two binary matrices. It gives an
explicit obstruction that must occur in every counterexample. A separate
extension lemma removes the case of six or more lows with the same
four incident cliques. Neither argument uses critical graph density,
the [fourth-color bound](TRIANGLE_REOPEN.md) or an instance search.

The full [Conjecture 12.1](HIGH_CLIQUES.md) and the unrestricted
independent-low, four-clique case remain open.

## 1. The rank test

The highs form disjoint four-cliques. The lows are independent, with
four neighbors in four different cliques. Each high is called a port.
In the original problem a port meets two lows. The rank test works
without this last assumption.

All ranks below are over $\mathbb F_2$. Use one row per low and write
$I$ for the set of cliques. Let $T$ be the incidence matrix between
lows and cliques. For each clique label its four ports with the four
pairs of bits $(a,b)$ in any order. Adjoin to $T$ two columns per
clique, the two label bits at its incident lows, zero elsewhere.
Call this larger matrix $B$. For a set $X$ of lows put
$$r(X)=\operatorname{rank}T[X],\qquad b(X)=\operatorname{rank}B[X].$$
Brackets restrict rows. Within a clique, the three columns span all
even subsets of its four ports, evaluated on the incident lows.
Thus $b(X)$ is independent of the labeling.

**Theorem.** The graph is four-colorable if for every set $X$ of lows
$$\boxed{2|X|\le 3r(X)+b(X)+1.} \tag{1}$$

A stronger test uses $B_J$, which keeps $T$ and the extra columns of
just the cliques in $J\subseteq I$. Write $q_J(X)$ for its rank on $X$.
It suffices that for every $X,J$,
$$|X|\le r(X)+q_J(X)+|I\setminus J|. \tag{2}$$
Indeed $q_J\ge r$ and $q_J+2|I\setminus J|\ge b$. A failure of (2)
therefore gives $2|X|\ge3r(X)+b(X)+2$.

There is a useful way to read (1) in the original graph. Let $C$
have the lows as vertices, with an edge for each port joining its
two lows. Let $a(X)$ be the dimension of the space of subsets of
$X$ whose edge cut in $C$ is a union of entire four-clique classes
of edges. This is the left kernel of $B[X]$. Indeed the four cut
indicators at a clique must be orthogonal to every even subset of
the four ports, so they must all agree. Hence (1) says
$$|X|+a(X)\le 3r(X)+1.$$

**Corollary.** Suppose the only subsets with such cuts are the empty
set and the whole low set. If the lows can be partitioned into three
sets of independent rows of $T$, the graph is four-colorable.
Indeed $a(X)\le1$ and $|X|\le3r(X)$. More generally a certificate
for (1) consists of assigning two copies of each low to three
independent sets of rows of $T$, one independent set of rows of
$B$, and a single spare place. The rank lemma below shows that
such a certificate exists whenever (1) holds.

**Structure of the remaining witness.** Suppose (2) fails. Choose
$X,J$ maximizing the shortfall $|X|-r(X)-q_J(X)-|I\setminus J|$,
then minimizing $|X|$, then maximizing $|J|$. Assume at most two
uses per port. The following hold simultaneously.

* Every low of $X$ belongs to a dependence among the rows of
  $B_J[X]$. Deleting a row must reduce the shortfall strictly,
  so neither rank can drop.
* At a clique in $J$, either all four ports occur in $X$ or
  **every used port occurs twice**. Indeed a dependence gives
  equal parities on the four ports. If one port is absent all
  parities are even. Take a dependence containing any proposed
  single occurrence to get a contradiction.
* Every clique outside $J$ meets $X$ in **at least three distinct
  ports**. Putting that clique back into $J$ must increase the rank
  by two, since it reduces the penalty by one and ties would favor
  the larger set. On one or two ports the incidence column already
  leaves room for at most one new direction.

## 2. Why two bits suffice

Four distinct colors have even parity in both coordinates. It is
enough to make **one bit odd** at each low. We can choose which bit
separately for each low.

Suppose we can choose one of the two extra columns per clique
and split the lows into two sets so that

* the first set is independent in $W$, the matrix consisting of
  $T$ and the chosen columns, and
* the second is independent in $T$.

In each clique name the chosen bit $b$, interchanging coordinates
if necessary. Give port $(a,b)$ of clique $i$ the color
$$(a+u_i+v_i b,\ b+t_i).$$
This permutes the four colors for any choices of the three bits
$u_i,v_i,t_i$. On the first set solve for $u,v$ to make the
first bit odd, and on the second solve for $t$ to make the second
bit odd. The coefficient matrices are the two independent row
systems above. Every low has a missing color and the lows are
independent.

The extra freedom lies in choosing **which** bit to switch at
each clique. A single fixed choice can fail at arbitrarily large
orders, as in §5.

## 3. Choosing the columns and the rows

Here is the needed form of Rado's independent representative theorem.
For finite families $F_i$ of vectors let $R(J)$ be the rank of their
union for $i\in J$, including a fixed background of vectors. If
$$|J|\le R(J)+d\qquad(J\subseteq I),$$
we can keep at most one vector per family and still have rank at
least $|I|-d$, including the background. The integer $d$ may be
negative.

*Proof.* Call equality sets tight. They are closed under union by
submodularity. To shrink family $i$, take the union of the tight
sets avoiding $i$, if any. Some vector of $F_i$ raises the rank
of this union by the inequality for adjoining $i$. Keep just this
vector. It also raises the rank of every tight set avoiding $i$.
For the other sets avoiding $i$, the unit of slack suffices when
we adjoin $i$. If there are no tight sets avoiding $i$, discard
the whole family. All inequalities survive. Continue through the
families and apply the final inequality to $I$. □

For the certificate at the end of §1, take a family for each copy
of each low. Its options are its row in any of the four separate
matrix spaces or the same unit vector in a fifth, one-dimensional
space. Take $d=0$ and use (1).

For (2) let $N$ be the number of lows. Give each low $x$ a different
indeterminate $z_x$, and put $Z=\operatorname{diag}(z_x)$. Work
over the rational function field over $\mathbb F_2$.

**Row splitting.** For any binary matrix $M$ on these lows, the
rank of $[ZM\mid T]$ equals the largest number of rows that can be
split between independent sets of $M$ and $T$. In a square minor,
expand along the first block of columns. The set of rows used by
that block determines a distinct monomial in the $z_x$. Its
coefficient is the product of the two corresponding minors.
Conversely, any two disjoint independent sets supply such a
nonzero coefficient by taking suitable columns from each block.

Fix $J\subseteq I$ and put $s=|I\setminus J|$. Give low $x$ the
two options $(B_J[x],0)$ and $(0,T[x])$ in separate spaces. By
(2) the rank lemma with $d=s$ gives a split of at least $N-s$
rows. Thus
$$\operatorname{rank}[ZB_J\mid T]\ge N-s.$$
Now use the rank lemma on **columns**. The background is
$[ZT\mid T]$ and each clique offers its two extra columns
multiplied by $Z$. The last inequality says exactly that
$|J|\le R(J)+|I|-N$. We may keep one option per clique and still
have rank $N$, filling any unused choices arbitrarily. Row splitting
again gives the partition required in §2. This proves the theorem.

Conversely any such partition satisfies (2), by discarding the at
most $s$ selected columns outside $J$ and counting ranks on $X$.
Thus (2) characterizes this particular way of forcing odd parity.
A graph can admit many proper colorings without passing either test.

## 4. Removing repeated rows

Here we do need at most two lows per port. Call four cliques a
bundle if at least six lows see exactly those four cliques.

**Extension lemma.** Color all the other cliques in any way satisfying
the lows disjoint from the bundle. This coloring extends across the
bundle, allowing all lows to be colored last.

*Proof.* Let $h$ be the number of lows internal to the bundle,
so $6\le h\le8$. Each clique has at most $8-h$ remaining contacts.
At each low touching both the bundle and the outside, pick a color
missing from the already colored neighbors. Forbid that color at
each of its ports in the bundle. There are at most two prohibitions
per clique.

Choose the four clique permutations independently. We arrange that
each port meeting an internal low has one of two color distributions,
up to permutation. In sixths these are
$$A=(0,2,2,2),\qquad D=(3,1,1,1).$$

* If the prohibitions are on distinct ports with distinct colors,
  extend them to a bijection between ports and forbidden colors.
  Choose a uniform derangement relative to that bijection. All
  marginals are $A$. This covers zero or one prohibition as well.
* If two prohibitions are on one port, that port has no internal
  contact. Give it a permitted color and permute the other three
  uniformly, giving $A$.
* If two distinct ports forbid the same color, assign that color
  uniformly to one of the other two ports, then permute the remaining
  three colors uniformly. The first two marginals are $A$ and the
  other two are $D$.

For one internal low the rainbow probability is the permanent of
the four weight rows divided by $6^4$. The numerator is at most
168, or 144 if all are $A$. Here is a short check. For rows $x,y$
put $p_{ij}=x_i y_j+x_j y_i$ for the six unordered pairs. The
permanent is the dot product of the two pair vectors after
complementing the pairs in the second. Their squared norms are

| Pair | Same special color | Different special colors |
|---|---:|---:|
| $A,A$ | 192 | 144 |
| $A,D$ | 156 | 156 |
| $D,D$ | 120 | 168 |

Pair the rows to avoid two identical $A$ rows in a pair whenever
possible, then apply Cauchy–Schwarz. If three identical $A$ rows
occur, they must use all three available colors and the fourth
row must take the omitted color, giving at most $6\cdot2^3\cdot3=144$.

For $h=6$ the union bound costs at most $6\cdot168/6^4<1$.
For $h=7,8$ there is at most one prohibition per clique, and
$8\cdot144/6^4<1$. A successful choice therefore exists. □

In particular, a smallest impossible system of rows with at most
two uses per port has no bundle. More generally one may remove
bundles, deleting all incident rows, test the remaining instance
by §1, and extend in reverse order. This is why we allow fewer
than two uses per port in the reduction.

We can also delete a duplicate low, since it can take the same
color as its copy. After deleting duplicates and removing bundles,
**every violation of (2) has $r(X)\ge2$**. To see this, suppose
$r(X)=1$. The lows all see the same four cliques and $n=|X|\le5$.
For $J=I$ the distinct rows of $B[X]$ have a common coordinate
one, so $n\le 2^{q_J(X)-1}$. This gives $n\le1+q_J(X)$ for
$n\le5$. If just one of the four cliques is omitted from $J$,
each remaining clique uses at least $\lceil n/2\rceil$ distinct
ports. Thus $q_J(X)$ is at least two for $n=3,4$ and at least
three for $n=5$, which suffices. With two omitted, the same
bound suffices. With three or more omitted use $q_J(X)\ge1$.

## 5. An infinite family where the choice matters

Take odd $m\ge5$, indexing cliques modulo $m$. Use two layers of
lows $x_i,y_i$. For $k=0,1,2,3$, port $k$ of clique $i$ meets
$x_{i-k}$ and $y_{i-\pi(k)}$, where $\pi$ swaps 0 and 2 and fixes
1 and 3. Write $k=2a+b$.

Rows of $T$ occur in twin pairs. On just one layer, the $m$ rows
have only their total sum as a dependence. Indeed any dependence
makes every four consecutive coefficients sum to zero. Subtracting
consecutive equations gives period four, hence constancy.
So $r=m-1$ on the full set.

With the initial choice of the low bit $b$, all columns of $W$
agree on twins and have even weight within a layer. Thus even the
two ranks together are at most $2m-2$. This choice always fails.

In $B$, adding the two rows at each twin pair gives, on the high-bit
columns, the vectors $e_i+e_{i+2}$. These span the even-weight
space of dimension $m-1$. Equivalently the map taking columns
to their differences on twins kills $T$ and has rank at least
$m-1$ on $B$. Hence $b(X)\ge 2m-2$ on the whole set.

If $X$ omits a twin pair, $r(X)$ is the number of represented
pairs and $|X|\le2r(X)$. The same inequality holds if all pairs
are represented but at least two rows are absent. In these cases
(1) follows from $b(X)\ge r(X)$. If at most one row is absent,
$r(X)=m-1$ and $b(X)\ge2m-3$, enough for (1) for $m\ge5$.
So rearranging the bits succeeds at every order in this family.

For a limitation, take four cliques and eight lows, with two lows
seeing port $k$ in all four cliques for each $k$. Here $r=1,b=3$
and even (2) fails for the full sets. Giving port $k$ color $k$
works immediately. This is also a bundle.

There is a sharp limitation even after both reductions. Split six
cliques into three pairs. For each of the three ways to choose
two pairs, take four lows, one reading port $k$ in all four chosen
cliques for each $k$. Each port has two uses. The twelve rows
are distinct and each support occurs only four times. The three
support vectors have rank two, and the four port labels give
three independent functions (constant and two bits). Hence
$r=2$, $b=6$, and $12>2+6$ violates (2). Giving every clique the
same port coloring makes all twelve lows monochromatic in their
neighborhoods. The rank-two obstruction is real even though the
coloring is easy.

## 6. Checks and open problem

[RankChoice.lean](../proofs/bk9-core/RankChoice.lean) proves the
partial representative theorem from the rank axioms. Its
`two_stage` theorem checks both selection steps under the stated
rank and transfer hypotheses. [TwoBit.lean](../proofs/bk9-core/TwoBit.lean)
proves the coloring construction on port data from solvability of
the two systems, the numerical obstruction and the exact permanent
and union-bound estimates. These are partial formalizations.
The matrix interpretation, determinant argument, passage from
independence to solvability, probability argument and family in §5
are on paper.

From `proofs/bk9-core` run

    lake env lean -DwarningAsError=true RankChoice.lean
    lake env lean -DwarningAsError=true TwoBit.lean

[The script](../research/blockers/two_bits.py) uses binary elimination
and shortest augmenting paths. It tests (1) by packing two copies
of each row. For (2) it first tries the given labeling. If necessary
it chooses columns by independent representatives, computing the
rank of each formal matrix by row splitting. No rational functions
need to be stored. Successful runs check all clique permutations and
all incidences against the output colors. Failed packing tests check
the rank shortfall directly. From the repository root run

    python3 research/blockers/two_bits.py

| Cliques | Generated instances | Passed (1) | Colored with initial labeling |
|---:|---:|---:|---:|
| 8 | 50 | 50 | 50 |
| 20 | 50 | 50 | 50 |
| 56 | 50 | 50 | 50 |
| 100 | 50 | 50 | 50 |
| 250 | 10 | 10 | 10 |
| 500 | 3 | 3 | 3 |

These are seeded examples with prescribed degrees, not a uniform
sample or an enumeration. The script also checks that the cyclic
examples at $m=5,7,13,31$ fail with the initial labeling and are
colored by the rearrangement. The theorem is independent of all runs.

**What remains.** A counterexample would leave a nonempty system
after removing bundles. In that system some $X,J$ must violate
(2), so in particular $2|X|\ge 3r(X)+b(X)+2$. The argument does
not preclude such a concentration of dependencies. A way to color
that part while retaining control of its boundary would go beyond
the rank test.
