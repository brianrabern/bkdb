# A local test for Conjecture 12.1

A **high** has degree five. A **low** has degree four. Work with
5-critical graphs of maximum degree at most five in which the highs
induce disjoint cliques and no outside vertex sees two vertices of a
high four-clique. These are the hypotheses of
[Conjecture 12.1](HIGH_CLIQUES.md#2-the-conjecture).

> **Equivalent conjecture.** In each such graph other than $K_5$,
> some two nonadjacent vertices have a three-vertex path in their
> common neighborhood.

The path may have a chord. Neither endpoint of the nonadjacent pair
has a prescribed degree. In fact if **both are high**, it suffices
to find any three common neighbors. They automatically form a triangle.
Then we can name the [three deletions](AGREEMENT_ORE.md#a-test-on-three-deletions)
immediately. Delete both neighbors of the first high off the triangle
and either neighbor of the second high off it. The two highs see the
same three colors, so both must use the remaining color.

[Lean proves the equivalence](../proofs/bk9-core/AgreementCriterion.lean).
**Existence remains open.** The results below explain the reduction
and give a second way to handle contacts far apart in a low component.

## Four choices

Let $x,y$ be nonadjacent highs and let $T$ be any three common neighbors.
All three are low, since a common high would put $x,y$ in one clique.
Color the graph outside $T+x+y$. Each of $x,y$ has at least two
available colors. If they have a common color, use it on both.
Each member of $T$ now has more colors than its degree in $T$, so
we can finish greedily.

Thus the two lists are disjoint pairs, giving four choices for $(x,y)$.
Each component of $T$ can be colored if one vertex in it sees a repeated
outside color. That vertex has a spare color. Color toward it.

* An isolated vertex of $T$ can block at most one choice. Its two
  further neighbors have fixed colors. To block, the colors of $x,y$
  must be the complementary pair, in the order prescribed by the lists.
* A component with a leaf can block at most two choices. The leaf
  has one further neighbor of fixed color. Exactly two choices repeat
  that color at the leaf.

If $T$ is not a triangle, these costs sum to at most three. This proves
the claim about two highs **without induction**.

[Grid.four](../proofs/bk9-core/AgreementGrid.lean) gives the general
form. Take any set $T$ of lows into which $x,y$ each send at least three
edges. Choose common neighbors $D$ in $T$ meeting every component, each
of degree at most one in $T$. Then

$$
                  4 \le \sum_{v\in D}(1+d_T(v)).
$$

The requirement on $D$ matters. A common neighbor of degree two in $T$
can have no further neighbor of fixed color.

## A pair of either degree

Now suppose $G$ is a least counterexample, so the conjecture holds at
every smaller order. In particular $G$ contains no triangle with two
nonadjacent high tips, by [terminal reduction](AGREEMENT_ORE.md).
Suppose two nonadjacent vertices $x,y$ have a connected triple $T$
of common neighbors. The four choices argument disposes of the case
when both are high.

Otherwise there are at most three edges from $x,y$ to the exterior of
$T+x+y$ altogether. Whatever the exterior coloring, put $x,y$ back
in a common color. This buys one color at every member $v$ of $T$.
Its list now has size at least $d_T(v)$, with strict inequality if
$v$ is low. A single strict inequality lets us finish. Hence every
member of $T$ is high. Connected highs form a clique. Both $x,y$ must
now be low, since a high tip would give a high four-clique with
three contacts from the other tip.
[Lean](../proofs/bk9-core/AgreementCommon.lean)

We still have to exclude this high triangle with two low tips. First
we need to understand what an agreement can look like in a smaller set.

### Three neighbors left

Suppose $R$ is a proper subset of the vertices and $u,v$ are distinct
vertices of degree at most three in $G[R]$. Suppose every four-coloring
of $G[R]$ makes them equal. Add $uv$ and take a 5-critical subgraph $H$.
It uses $uv$ and both ends are low in $H$. Every high of $H$ keeps its
whole neighborhood from $G$. Thus $H$ satisfies the frame hypotheses,
so it is 5-Ore by minimality.

If $H=K_5$, the neighbors left at $u,v$ are exactly the same triangle.
Otherwise take a terminal triangle of $H$. It must contain the new edge,
since its high tips cannot be $u,v$ and an intact terminal would survive
in $G$. Write the triangle $u,v,w$ and the high tips $a,b$. In $G$,
$u,v$ have the connected common triple $a,w,b$. Neither can be high,
since each sees the nonadjacent highs $a,b$. The preceding argument
makes the triple a clique, impossible.

So **the only possibility is the same triangle**.
[Least.twins](../proofs/bk9-core/AgreementTwins.lean)

### One more triangle

Return to the high triangle $T$ with low tips $x,y$. Each $i$ in $T$
has one further neighbor $t_i$. It must be low. A high neighbor
would join the entire high triangle, violating single contact.

No third vertex $z$ can see all of $T$. Such a vertex is low by the
same argument, and the three tips are independent, since an edge would
complete a $K_5$. Put the three tips in one color after coloring the
exterior. They have just three edges to it altogether. The triangle
can take the other three colors.

Let $R=V(G)\setminus(T\cup\{x,y\})$. For **every** coloring of $R$,
put $x,y$ back in one color. The three lists on $T$ must be identical
two-element sets, since otherwise the triangle can be colored.
Consequently the $t_i$ all have the same color.

There are at least two distinct $t_i$, by the third-tip observation.
Each has at most three neighbors in $R$. By the result just proved,
each has exactly three there. Hence each sees only one member of $T$,
so the three $t_i$ are distinct. Applying the same result to two
pairs with a common end shows they all see **one and the same triangle**
in $R$. This gives three tips on that triangle, a contradiction.

This is a variant of the [high triangle reduction](TRIANGLE_SLIDES.md#removing-a-triangle).
The extra step here handles a general mixture of high cliques, where
adding an edge might create a critical Ore subgraph larger than $K_5$.
[Least.noDiamond and Least.flexible](../proofs/bk9-core/AgreementDiamond.lean)

In particular every pair of distinct vertices with at most three
neighbors each in a proper induced subgraph **can be colored differently**
there. Also, every outside vertex sees at most two members of any
four-clique.

This finishes the equivalence. The proposed path cannot occur in a
least counterexample. Conversely every 5-Ore member other than $K_5$
has a terminal triangle and thus contains the path.

## When the contacts are far apart

Here is a complementary way to make vertices agree when we want them
to. Continue to assume a least counterexample.

> **Four forced colors.** Delete at least two vertices, leaving $R$.
> Take at most four vertices $P$ of $R$, each of which lost a high
> neighbor. Suppose two members of $P$ are adjacent original highs.
> If $P$ uses all four colors in every coloring of $G[R]$, then
> $P$ is a four-clique.

Add one new vertex $z$ adjacent just to $P$. Take a critical subgraph
$H$. It contains $z$ and all four incident edges. Each surviving high
is an original high and retains all its original neighbors in $R$.
The new vertex cannot touch a high four-clique. Any member it touched
would have lost a high neighbor, which in $G$ would see all four
members. Thus $H$ is in the class, and is 5-Ore by minimality.

If $H=K_5$, we are done. Otherwise its terminal triangle must contain
$z$. Its other two vertices see both nonadjacent high tips, so they
were low even in $G$. Consequently the only possible original highs
in $P$ are the two nonadjacent tips, a contradiction.

**Application.** Suppose $x$ is in a high triangle and $y$ belongs to
a different high clique of order at least two. Take a connected set
$T$ of lows into which each sends at least three edges. Then $x,y$
cannot have even **one** common neighbor in $T$.

Indeed delete $T+x+y$. The remaining neighbors of $x,y$ form a set
$P$ of size at most four. Each lost a high neighbor, two are adjacent
highs from the triangle, and a high neighbor of $y$ is nonadjacent to
both. Thus some coloring misses a color on $P$. Give that color to
$x,y$. A shared neighbor in $T$ would have a spare color, and we could
finish by coloring toward it. The other contacts can be arbitrarily
far away in $T$.
[Least.rainbow, Least.together and Least.scattered](../proofs/bk9-core/AgreementFuse.lean)

The [one-short list theorem](ONE_SHORT.md) also applies to either
high individually. Three contacts into a connected low set force a
triangle in the set, regardless of the other high cliques.

## Verification

In `proofs/bk9-core` run `lake build LowSplit ForcedEdge` followed by
`lake env bash verify-agreement.sh`. This recompiles the agreement
files in a temporary directory, treats warnings as errors and prints
the statements and axioms.

[Independent check](../research/blockers/check_overlap.py) with standard
Python. Grow every clustered low-split history from $K_5$. For each
nonadjacent high pair with three common neighbors, try both orders and
both choices of the last deletion. Check four-colorability directly
with and without the added edge. The counts include repeated isomorphic
graphs. See [the classification](SEVEN_STATIC_GRAPHS.md) for the eight
isomorphism types.

| Order | Histories | Pairs | Deletion tests |
|---:|---:|---:|---:|
| 5 | 1 | 0 | 0 |
| 9 | 15 | 15 | 60 |
| 13 | 270 | 450 | 1,800 |
| 17 | 540 | 1,620 | 6,480 |

This checks the direction from the known Ore graphs to the test.
It gives no exhaustive search over potential counterexamples.
