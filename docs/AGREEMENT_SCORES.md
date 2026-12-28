# What would finish Conjecture 12.1?

**Status.** A diagnosis and a change of approach. The score formulas
below are paper deductions from the [whole-block test](CONJECTURE_12_1.md).
They have small [independent computational checks](../research/blockers/agreement_scores.py).
There is no proof here of the global nonvanishing assertion.

## The counts run in opposite directions

In a least counterexample let $m$ count high cliques and $r$ count low
components. Both vertex classes are nonempty. Indeed all highs would
give a union of cliques, and all lows would give $K_5$ by Brooks.

Stiebitz proved Gallai's component conjecture in 1982. It gives

$$m\le r.$$

See [Theorem 4 and reference 14 here](https://kam.mff.cuni.cz/kamserie/clanky/2006/s800.pdf#page=3).
The [distinct representatives argument](DISTINCT_CLIQUES.md) needs
$r\le m$, even before checking the offers of any smaller family.
Thus it could apply to the entire graph only at equality. This is a
limitation of a sufficient condition. It does not refute an attempt
to derive that condition by exploiting the special hypotheses.

A different problem persists even if we allow arbitrarily many
components to use the same clique. In [this 15-vertex example](TRIANGLE_RINGS.md)
no coloring simultaneously repeats a color at a vertex of every low
component, but **every** proper coloring of the highs extends.
The example is colorable and hence is not a critical counterexample.
Any argument imposing repetitions needs to explain how it uses
criticality or handles these extensions separately.

Stiebitz also gives a way to measure the value of a component bound.
With $h$ highs and $\ell$ lows, the non-Ore density estimate gives
$\ell\le h+2$. Thus $n\le 2h+2\le 8r+2$. If all the high cliques
are fours we already have [a coloring theorem](LOW_SLIDES.md).
Otherwise $h$ is even and $h\le 4r-2$, so

$$ n\le 8r-2.$$

In particular three low components means at most **22 vertices**.
Pushing that case alone cannot address a family of growing order.

## Keep the exact extension condition

Here is a way of retaining the entire Gallai tree while replacing it
by a single function of **pairs of high vertices**. It applies to every
number of components. In the least counterexample every low has degree
four and each low component is a Gallai tree.

**Score lemma.** For each low component $D$ we can compute integers
$k_D,w_{uv}$ from its blocks and contacts such that

$$
S_D(f)=k_D+\sum_{\{u,v\}\subseteq N_H(D)}w_{uv}\,[f(u)=f(v)]
$$

is nonnegative for every coloring of the highs. It is positive exactly
when that boundary coloring extends over $D$. The weights can have
either sign. We test extension over $D$ alone, with the colors fixed
at its high neighbors.

**Proof.** Use four unit vectors for the colors. At a low $i$ start with

$$
R_i=\mathbf 1-\sum_{u\in N_H(i)} e_{f(u)}.
$$

In a failure each block $B$ contributes its palette vector $Y_B$ at
each of its vertices, and these contributions add to $R_i$.
The required number $d_B$ of ones is the internal degree of the
block. Bridges count as blocks. This is the
[degree-list characterization](CONJECTURE_12_1.md#why-one-color-suffices).

Compute candidate vectors with **no assumption of failure**. While
blocks remain, choose a vertex $i$ incident with just one remaining
block $B$. Take $Y_B=R_i$, subtract $Y_B$ from the current $R_j$ at
every $j\in B$, and remove $B$. Such an $i$ exists by the block tree.
Use the same choices for all $f$. The coordinate sum of a current
$R_j$ is always the sum of the remaining block degrees there. In
particular $\sum_a Y_B(a)=d_B$. Write $Z_i$ for the final remainders.

Set

$$
S_D=\sum_i\|Z_i\|^2+\sum_B(\|Y_B\|^2-d_B).
$$

The second summand for a block is $\sum_a Y_B(a)(Y_B(a)-1)$.
Each term is nonnegative on integers and vanishes precisely at zero
or one. Thus a zero score is exactly a successful decomposition into
block palettes. It excludes repeated contacts automatically since
a sum of palette vectors cannot have a negative entry. Conversely
any blocking decomposition is recovered by the elimination. For a
singleton we simply test its remainder.

All computed vectors are integer linear combinations of $\mathbf 1$
and the color vectors. Expanding the squares gives the displayed
formula since $e_a\cdot e_b=[a=b]$. $\square$

For example an isolated low scores twice the number of equal pairs
among its four contacts. For a low edge with triples of contacts $A,B$
write $m_A,m_B$ for their color multiplicity vectors. Pivoting at
the first end gives

$$
S_D=2\sum_a\binom{m_A(a)}2+\|m_A-m_B\|^2.
$$

The second term is precisely what can be lost by prescribing a
repetition. Different pivot choices change the score but preserve
its zero set.

## A consequence on a single high clique

Pad each high clique with empty positions to order four. Fix all
high cliques except $Q$. For each $D$, the permutations of $Q$
blocked by $D$ are **exactly the perfect matchings of a bipartite
graph** on the positions and the colors.

Indeed the score on this slice is a constant plus a sum of costs
of individual position-color assignments. Equalities between two
different positions of $Q$ are always false. Keep a cell if some
zero-score permutation uses it. Any perfect matching on the kept
cells has score zero. To see this, sum zero-score permutations
covering the matching, subtract the matching and partition the
remaining regular bipartite multigraph into perfect matchings.
The scores of all matchings in the new partition, including the one
subtracted, sum to zero. Each is nonnegative. The empty case is
immediate. This is the elementary face description of the
[Birkhoff polytope](https://www.math.kth.se/math/GRU/2012.2013/SF2742/texter/Birkhoff.pdf).

In particular, with the rest fixed, **one position-color assignment**
can certify any successful extension over $D$ as we vary $Q$.
The certifying cells can change when the rest changes. Gluing
independent local choices is exactly where caution is needed.

## A polynomial experiment on all cliques

A second encoding makes the degree cost of a whole component small.
Take four algebraically independent color labels $t_1,\ldots,t_4$
over the rationals. One scalar variable $x_u$ at each position takes
the label of its color. Work over the rational function field of
the labels, enlarged by independent coefficients below.

Every computed vector $A$ above has a formal expression
$\alpha\mathbf 1+\sum b_u e_{f(u)}$. Use the power sums

$$ p_j(A)=\alpha\sum_a t_a^j+\sum_u b_u x_u^j. $$

On evaluation these are $\sum_a A(a)t_a^j$. Test the following
polynomials for zero.

* For a final remainder $Z_i$, use $p_1(Z_i)$.
* For $d_B=1$ use $(p_1^2-p_2)/2$ on $Y_B$. For $d_B=3$ use the
  same test on $\mathbf 1-Y_B$.
* For $d_B=2$ use $(p_1^3-3p_1p_2+2p_3)/6$ on $Y_B$.

For an integer vector of sum $s=1,2$ the last two tests, respectively,
give the coefficient of $z^{s+1}$ in
$\prod_a(1+t_a z)^{A(a)}$. A negative entry gives a nonzero
coefficient of $t_a^{s+1}$ by the generalized binomial formula.
Nonnegative entries give a polynomial in $z$ of degree $s$.
When all tests vanish the final equations bound every nonnegative
entry of $Y_B$ by one, since each initial $R_i$ is at most one in
each coordinate. Thus simultaneous vanishing is exactly blockage.

Combine the tests for each $D$ linearly with separate independent
indeterminates as coefficients to get $P_D$. The single polynomial

$$P=\prod_D P_D$$

has a nonzero evaluation on the product of the permutation sets
exactly when the graph is four-colorable. Each component costs
at most three degrees. In fact $\deg P_D\le b_D/2$, where $b_D$
counts contacts. By the [boundary lemma](LOW_SLIDES.md#the-reduction)
below six contacts only singletons and four-cliques occur. These
need at most one and two degrees respectively. Therefore

$$\deg P\le \frac12\sum_Q |Q|(6-|Q|)\le\frac92m.$$

For perspective, on $m$ full four-position permutation sets it takes
degree at least $6m$ to be nonzero at exactly one point. Alternate a
polynomial over the permutations in each group. A surviving monomial
needs four distinct exponents in each group, costing at least
$0+1+2+3=6$. Compare Hegedüs and Károlyi,
[Covering the permutohedron by affine hyperplanes](https://real.mtak.hu/216654/1/s10474-024-01462-7.pdf).

**The degree gap alone proves nothing about existence.** Even four
linear factors $\prod_a(x_u-t_a)$ vanish everywhere. It is essential
to use how actual factors are built from the contacts.

## A decision test for this approach

For the permutation set of $Q$, the elementary symmetric polynomials
of its four variables equal the corresponding constants in the four
labels. Reduce the highest homogeneous part of $P$ modulo the
**homogeneous** elementary symmetric polynomials of each group. A
nonzero class suffices. Indeed the homogeneous quotient has dimension
$24^m$ by the usual coinvariant basis (or eliminate by the monic
complete homogeneous polynomials of degrees $1,2,3,4$ in successive
tails). The filtered quotient by the equations with constants has
at most this dimension and evaluates onto all functions on $24^m$
points by interpolation. Hence the associated graded quotient is
exactly the homogeneous quotient.

**A failed shortcut.** Keeping just the highest degree test in
every factor already fails on the 15-vertex example above. For a low
triangle, let the pivot see $u,v$. Its cubic test comes from the
signed palette $\mathbf 1-e_{f(u)}-e_{f(v)}$. It is nonzero exactly
when the two colors agree. Thus the product of the three cubic tests
vanishes on every permutation assignment for every choice of the
three pivots. In particular its leading part is zero in the homogeneous
quotient. The lower-degree tests contain the information we need.
For each of these triangles, two vertices share one contact and their
other contacts are distinct positions of the same clique. The linear
difference of these rows never vanishes.

**Next decision test.** Allow an arbitrary test from each component,
including the linear remainders, and ask whether *some* such product
survives in the homogeneous quotient. This is a sufficient condition.
Before trying to prove it, look for colorable instances on which every
component can block somewhere and all such certificates fail. Even a
failure of this stronger test need not refute the conjecture. The
exact nonnegative score omits no assignments.

Run the following with assertions enabled.

~~~sh
python3 -B research/blockers/agreement_scores.py
python3 -B research/blockers/ring_examples.py
~~~

The first compares the integer score and the polynomial tests with
direct list coloring on 26,176 assignments across ten pieces, with
two elimination orders. It checks two graphs on pairs of high triangles
and all 27 pivot choices of the failed shortcut. The second checks
the example graphs independently, including connectivity.

A separate possible route uses [Brouwer's affine cover bound](https://ir.cwi.nl/pub/2507/2507D.pdf)
after [pairing the colors](PAIR_CLOSURE.md). In each fixed pairing
slice, a minimal subcover by $k$ nonempty affine blockers has joint
equation rank at most $k-1$. One must take a minimal subcover **on
the slice**. A component indispensable on the whole domain can become
redundant there. This distinction prevents simply summing the ranks
of the three pairings.
