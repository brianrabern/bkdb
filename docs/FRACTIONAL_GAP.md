# Why the 5/6 bound fails for fractional colouring

The [unweighted independence theorem](BK_CONSEQUENCES.md#2-the-sharp-56-independence-bound)
gives $|V(G)|\le (D-g)\alpha(G)$ whenever $g\ge1$, $D\ge6g+3$,
$\Delta(G)\le D$ and $\omega(G)\le D-g$. Put $m=D-g$.

**For each such pair $(D,g)$, the following two statements about all finite
graphs under these caps are each equivalent to $g=1$.**

* For every nonnegative real vertex weight $w$, some independent set $I$
  satisfies $w(V)\le m w(I)$.
* There is a fractional colouring of cost at most $m$.

At gap one, BK gives an ordinary $m$-colouring. Its classes with coefficient
one give the fractional colouring. One class weighs at least $w(V)/m$.

## First counterexample

Join $K_{11}$ to a five-cycle, adding every edge between them. The result
has 16 vertices, maximum degree 15 and clique number 13. Give each clique
vertex weight 2 and each cycle vertex weight 1. Any independent set lies
in one part and weighs at most 2. The total weight is 27, exceeding
$13\cdot2$.

Each clique vertex needs a separate unit of colour. The five independent
pairs on the cycle, each with coefficient $1/2$, cover the cycle for
$5/2$. Thus $\chi_f=27/2$.

This also pinpoints a problem with extending the exchange proof. A single
clique vertex is a maximum-weight independent set. All the other vertices
are private to it. Replacing it by two nonadjacent cycle vertices increases
cardinality while preserving weight. Maximal weight cannot rule out
this pair.

## Every gap from two on

Write $g+1=3a+b$ with $0\le b<3$. Let $h=D+1-5a-2b$. Take the complete
join of $K_h$, $a$ copies of $\overline{C_5}\cong C_5$ and $b$ independent
pairs. The degree assumption gives $h\ge1$. The order is $D+1$ and the
universal vertices have degree $D$. A largest clique takes every universal
vertex, two vertices per cycle and one per pair, so

$$
\omega=h+2a+b=D-g=m.
$$

As before give the universal vertices weight 2 and all others weight 1.
Every independent set has weight at most 2, and

$$
w(V)=2h+5a+2b=2m+a.
$$

For any fractional colouring with coefficients $p_I$, summing the coverage
inequality at each vertex times its weight gives
$w(V)\le\sum_I p_I w(I)\le2\sum_I p_I$. Equality is attained with
singletons of coefficient one in the universal clique, the five half-weight
pairs in each cycle and coefficient one on each independent pair. Hence

$$
\chi_f=m+\tfrac12\left\lfloor\frac{g+1}{3}\right\rfloor .
$$

This is a strict violation whenever $g\ge2$, for arbitrarily large $D$
even with $g$ fixed. The Hall ratio still equals $m$. The upper bound
follows by applying the unweighted theorem with the same caps to each
induced subgraph, and a largest clique gives the lower bound.

## Regular examples

Make two disjoint copies of the vertex set, retaining the original graph
on each side. For distinct original vertices $x,y$ that are nonadjacent,
add edges from each copy of $x$ to the opposite copy of $y$. Do not
connect copies of the same vertex. Each vertex sees exactly one copy of
each other original vertex, so the resulting graph is $D$-regular.

A clique meeting both sides has at most two vertices on either side,
since the original graph has at most two nonneighbours per vertex apart
from itself. The clique number is therefore still $m$. Copy the weights
on both sides. An independent set has weight at most 4 while the total
is $4m+2a$. This proves the same lower bound on fractional cost.
Regularity alone cannot rescue the conjecture.

## The ceiling form

For each degree cap $D\ge9$ consider the proposed bound

$$
\chi_f(G)\le\max\{\omega(G),\lceil(5D+3)/6\rceil\}.
$$

For $9\le D\le14$ the ceiling is $D-1$. Apply BK with degree cap
$\max\{D,\omega+1\}$. For $D\ge15$ set $g=\lfloor(D-3)/6\rfloor$.
Then $g\ge2$ and the ceiling is $D-g$, so the examples above apply.
These statements concern arbitrary finite graphs. For vertex-transitive
graphs, averaging a maximum independent set over all automorphisms gives
$\chi_f=|V|/\alpha$, so the unweighted theorem already implies the bound
in that setting.

## Lean verification

All theorem names below are in `BK9.WeightedGap`.

| Source | Result |
|---|---|
| [Examples.lean](../proofs/bk9-core/FractionalGap/Examples.lean) | `Cover` uses finite independent-set families and nonnegative real coefficients. `obstruction` gives the two-valued weight witness and exact fractional cost. |
| [Regular.lean](../proofs/bk9-core/FractionalGap/Regular.lean) | `regular_obstruction` proves the degree, clique cap and both failures for the regular construction. |
| [FractionalGap.lean](../proofs/bk9-core/FractionalGap.lean) | `weighted_iff`, `fractional_iff` and `ceiling_iff` give the three universal classifications. |
| [Audit.lean](../proofs/bk9-core/Audit.lean) | Checks the theorem statements, axioms and the cost of the 16-vertex example. |

From `proofs/bk9-core` with the pinned dependencies installed, run

~~~sh
lake build
lake env lean Audit.lean
bash verify-gap.sh
~~~

The final script replays both counterexample proofs independently of BK
using the Lean kernel, Lean4Lean and Nanoda. The classification theorems
use the project's BK proof for their positive directions and are checked
in the main build and audit.
