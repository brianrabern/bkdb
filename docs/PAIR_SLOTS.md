# Enough pairs, even for the nonlinear tests

**Conjecture 12.1 is open.** In the setting of [Step 7](CONJECTURE_12_1.md)
there is always a choice of one test per low component for which the
differentiated Vandermonde has a nonzero **summand**. The summands
might cancel. There is a [30-vertex warning](#why-cancellation-matters)
even if we can choose the vertices to recolor.

[Lean](../proofs/bk9-core/AgreementSlots.lean) checks the contact
summation, the numerical bound, the expansion inequality and the
matching implication from the stated local counts. The derivation of
these counts from the graph, the polynomial arguments and the example
below are on paper, with [computational tests](#checks).

## Why change the representatives?

Stiebitz's [component bound](https://kam.mff.cuni.cz/kamserie/clanky/2006/s800.pdf#page=3)
says there are at least as many low components as high cliques.
Giving each component its own high clique could work only at equality.
A permutation of four colors has six pair differences. Can we use these
instead? The issue is that some components need two or three of them.

Use the [block elimination and tests](AGREEMENT_SCORES.md).
Here are the hypotheses needed. High cliques of order $s\le4$ have at
most $6-s$ low contacts per vertex. Lows have degree four and induce a
Gallai forest. For each low component $D$ there is a coloring of the
highs blocking it, and another allowing extension over it. In a least
counterexample the first follows by coloring $G-D$ and the second
by coloring just the highs and $D$, since there are other components.

Pad each high clique with $4-s$ dummy positions. Colors in a clique
are a permutation of four labels. For a vector
$A=\alpha\mathbf1+\sum b_u e_{f(u)}$ use $p_j=\alpha\sum t_a^j+\sum b_u x_u^j$,
where $x_u$ takes the label of the color of $u$. Dummy coefficients
are zero. Say $A$ exposes a pair of positions in the same clique when
their coefficients differ.

**Choose one vector per component.**

1. If any final remainder $Z$ is sometimes nonzero, use it and
   the linear test $p_1$. Give it demand $d=1$.
2. Otherwise all final remainders are identically zero on colorings.
   Some block palette $Y_B$ sometimes fails to be a zero-one vector.
   Use $A=Y_B$ for an edge or cycle (including a triangle), and
   $A=\mathbf1-Y_B$ for a four-clique. Use demand $d=2$ for an
   edge or four-clique and $d=3$ for a cycle.

For demand two use $(p_1^2-p_2)/2$. For demand three we can use
$(p_1^3-3p_1p_2+2p_3)/6$ on **either** $A$ or $\mathbf1-A$,
or take half the difference of the two tests. Every test vanishes
when $D$ is blocked. On a cycle both palettes have size two in a
blockage. This freedom to take the difference will be useful.

Every chosen vector exposes pairs in at least two cliques. Otherwise
only one clique contributes anything except multiples of $\mathbf1$.
Varying its permutation can only permute the coordinates of the vector.
It cannot change whether a remainder is zero or a palette is zero-one.

Demand three really occurs in this test system. Join two low triangles
by a bridge. On the first triangle the two noncut vertices see $x,y$
and its cut vertex sees $x$. On the second replace $x$ by $z$,
keeping $y$. Take the three highs in separate cliques. The bridge
palette is always the color of $y$, and the remainders vanish. The
component extends exactly when $x$ or $z$ has the color of $y$.
Only the cubic tests detect this. This is a local example with
unused high capacity.

## A pair pays for the degree

For every exposed pair $u,v$ in $Q$,

$$
|N_D(u)|+|N_D(v)|\ \ge\ d .
$$

For demand one some contact is necessary. In the other cases write
the block equations at each low vertex $i$,

$$
\mathbf1-\sum_{w\sim i,\ w\text{ high}} e_{f(w)}
=\sum_{C\ni i} Y_C.
$$

They hold for **all** permutations because the final remainders vanish
identically. Subtract the equations after swapping $u,v$, then compare
one changed color. Up to a common sign the result is

$$
[ u\sim i ]-[ v\sim i ]=\sum_{C\ni i} a_C,
$$

where $a_C$ is the difference of their coefficients in $Y_C$.
In particular $a_B\ne0$.

Remove the node $B$ in the incidence tree of blocks and vertices.
Each vertex of $B$ lies in its own branch. Each branch contains
a nonzero left side. Indeed, if no other block in the branch has
nonzero coefficient, its root works. Otherwise take a furthest
block there with nonzero coefficient and any child vertex of it.
Only that block contributes at the child. The branches are disjoint,
so we even get $|B|$ distinct vertices seeing exactly one of $u,v$.
This proves the bound including for a long cycle.

## The matching

Choose **any two** exposing cliques per component. Make $d$ requests
for distinct pairs, as follows. Each request offers every exposed pair
in its allowed cliques.

| Demand | Requests | Charge to each of the two cliques |
| --- | --- | --- |
| 1 | One allowing either clique | 1 |
| 2 | One confined to each clique | 2 |
| 3 | One confined to each and one allowing either | 3 |

Each confined request charges two units to its clique. Each flexible
request charges one to each. Thus any subfamily $J$ charges
$2|J|$ units in total, and at most $d$ per component at each clique.

**Claim.** Every $J$ offers at least $6|J|/5$ distinct pairs.

Fix $Q$ of size $s$ receiving positive charge. Keep the components
charging it in $J$. Write their coefficient rows over the four
positions of $Q$. Two positions offer a pair precisely when their
columns are different. Keep one representative of each
column type. In each row two representatives have different entries.
Their contacts pay for the charge from that component. We may omit
the cost of a zero column only when a dummy represents it.

* If $s<4$, choose a dummy for the zero column. The $k$ remaining
  representatives pay for the whole charge
  by the pair bound. There are at least $3,5,6$ pairs for $k=1,2,3$
  respectively, while the charge is at most $k(6-s)$, hence at
  most $5,8,9$ respectively.
* If $s=4$, let $k'$ count **all** types, zero included if present.
  There are at least $3,5,6$ pairs for $k'=2,3,4$
  respectively and the charge is at most $2k'$, hence at most
  $4,6,8$ respectively.

The pair counts follow by putting all surplus positions in one type,
which maximizes the number of equal pairs. The contact sums use the
disjointness of low components. In either case three times the charge
is at most five times the number of pairs. Sum over $Q$ to prove the
claim. Hall now assigns all requests simultaneously, with no pair
used twice. In particular the two requests at demand two go to
different cliques, and the three at demand three split two and one.

## What the assignment buys

Let $P$ be the product of the **top homogeneous parts** of the
chosen tests, treating the labels as constants. Let

$$
V(z)=\prod_Q\prod_{u<v\text{ in }Q}(z_u-z_v).
$$

If $P(\partial)V\ne0$, then the graph is four-colorable. Indeed
positive-degree homogeneous symmetric differential operators on
a clique kill $V$ by alternation and degree. Thus $P$ is nonzero
modulo the homogeneous elementary symmetric relations. The
[filtered interpolation argument](AGREEMENT_SCORES.md#a-decision-test-for-this-approach)
then gives a coloring with every original test nonzero. For background
on multiplication by linear forms in this ring see
[Maeno, Numata and Wachi](https://arxiv.org/abs/0809.3558).
A theorem on powers of one form does not settle products of different
forms.

Expand by the product rule, grouping terms by the set of pairs hit
by each test. A linear factor of $V$ can be hit only once. Put
$L=\sum b_u x_u$ for each row, and write $b(e)=b_u-b_v$ on the
oriented pair $e=uv$. The assignment above gives one nonzero term.

* For a linear test its contribution is $b(e)$.
* For a quadratic test the top is
  $(L^2-\sum b_u x_u^2)/2$. The pairs are in different cliques,
  so the square terms in individual variables cannot hit both. The
  contribution is $b(e)b(e')$.
* On cycles use half the difference described above. Its top is
  $(L^3+2\sum b_u x_u^3)/6$. The mixed term $p_1p_2$ cancels.
  No cube of an individual variable can hit pairs in two different
  cliques. The contribution is $b(e)b(e')b(e'')$.

Multiply these nonzero numbers by the unused factors of $V$.
The product rule also includes **other** allocations, even allocations
using three pairs in one clique. The matching does not control their
signs or the relations among the remaining products of differences.

For example, in the all-linear case, if the rows can be independently
negated and positions ordered in each clique so that every row is
weakly decreasing there, the graph is four-colorable. Take strictly
decreasing $z$ in those orders. Every summand is nonnegative and at
least one is positive. The general case needs more.

## Why cancellation matters

Here is a 3-connected graph with 14 highs and 16 lows. It satisfies
the degree and single-contact conditions and each component can block
or extend. It is four-colorable. **Every linear remainder product
fails, even locally.**

Make high cliques $X=\{x,y\}$, $B=\{b_0,b_1,b_2,b_3\}$ and four
pairs $C_i$, indices modulo four. For each $i$ make two disjoint low
edges. The entries are the high neighborhoods of the ends.

| Edge | First end | Second end |
| --- | --- | --- |
| First | $C_i\cup\{x\}$ | $C_i\cup\{b_i\}$ |
| Second | $C_i\cup\{y\}$ | $C_i\cup\{b_{i+1}\}$ |

Each edge can block by giving the two extra neighbors the same color
outside the colors of $C_i$. To color the graph, give every $C_i$
the colors of $X$. Each first end then has two choices and each
second end at least one. Color the second end first.

The sole linear remainder of each edge, up to a scalar, is the
difference of its extra neighbors. The product contains

$$
\prod_{i=0}^3(x-b_i).
$$

It vanishes at every coloring because $B$ uses all four colors.
In the homogeneous quotient it is $x^4=0$. All linear requests
nevertheless have the matching proved above.

**Local version.** Choose any nonempty set $U$ of highs. Remove it
and all low components touching it, and fix a coloring of the rest.
For a high clique of order $s$ with $a$ selected positions we now
have $a+4-s$ available colors, padding with $4-s$ dummies. In each
test keep its part of the stated degree in the selected variables.
Equivalently set the other variables to zero in its top part.
A nonzero product modulo the smaller homogeneous relations suffices
to extend *every* exterior coloring, by the same interpolation proof.
In a critical graph even one such $U$ suffices for a contradiction.

In the example, let $a=|U\cap X|$, $b=|U\cap B|$. If $b>0$ and
$a<2$, the selected $B$ variables all occur as individual factors
from the edges to a fixed member of $X$. Their product is the last
elementary symmetric relation in width $b$. If $a=2$ or if $b=0$
and $a>0$, a selected $x$ (or $y$) gives

$$
x^{4-b}\prod_{b_i\in U}(x-b_i)=x^4=0
$$

in the quotient. If only helpers are selected every touched row
difference projects to zero. This exhausts all nonempty $U$.

**Repair.** Take $U=C_i=\{c,d\}$. The two incident edges each
have a quadratic test projecting to $c^2+cd+d^2$. The square of
this expression is nonzero in width four. For example reducing in
the order of the two dummies followed by $c,d$ leaves $c^2d^2$.
Equivalently, include in the colors of $C_i$ the two colors requested
by the first ends. Thus a single pair works and all helper pairs
can also be repaired together. The example defeats the linear method.
It does not defeat the mixed-degree criterion.

## Checks

From the repository root run

~~~sh
python3 -B research/blockers/flag_tests.py
python3 -B research/blockers/flag_bench.py --sample
python3 -B research/blockers/gadget_cover.py 332 433 333 42 44 33 321 431 422 442 444 411 322 311 222
~~~

The [normal forms](../research/blockers/flag_tests.py) use the monic
complete homogeneous relations in successive tails. The
[example and seeded sample](../research/blockers/flag_bench.py)
check the graph, all 435 double deletions, the 63 nonempty core choices,
the helper repairs and 8,400 generated collections of complete low
components, allowing repeats between trials. Each sample retained a
high coloring and a nonzero product when all degrees were allowed.
Of these, 51 used a later choice in the test ordering.

The [cover search](../research/blockers/gadget_cover.py) is separate.
Each digit gives a high clique size. Low components are cliques of
orders one through four with at least three distinct high neighbors,
at most two contacts per high per component and single contact at
high fours. Keep only components blocking a nonempty proper set of
high colorings. Unused contact capacity is allowed. There is no cover
for the fifteen listed profiles. This search excludes neither larger
profiles nor more general Gallai trees.

For completeness of that restricted search, take an inclusion-minimal
cover. Start with a component blocking the largest number of colorings
in that cover, up to position permutations. At each step some remaining
component must block the first uncovered coloring. Branch on the first
such component in a fixed order, excluding earlier candidates for that
step. Each component already chosen must retain a private coloring.
Every additional component consumes at least four contacts, so a bound
on the largest remaining set gives a safe volume cutoff.

**The unresolved question.** In a least counterexample, can we
choose a nonempty set of high positions and tests for its incident
components for which the product survives? A yes would finish the
conjecture. A no for some colorable graph would only limit this
sufficient condition. Counting more pairs alone cannot justify
nonvanishing.
