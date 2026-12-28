# What if one connected set carries the whole agreement?

Work in a least counterexample to [Conjecture 12.1](HIGH_CLIQUES.md#2-the-conjecture).
Write $R$ for a proper induced subgraph. A vertex of $R$ is **exposed**
if it lost a neighbor on passing to $R$. A set of vertices **agrees**
if its members have the same color in every four-coloring of $R$.
An exposed triple consists of three distinct exposed vertices that agree.

> **Descent.** Suppose exposed vertices $x,y$ agree in $R$. Let $D$
> be a connected set avoiding $x,y$, all of whose vertices have degree
> at most four in $R$. If deleting $D$ separates $x$ from $y$, then
> deleting some nonempty subset of $D$ leaves an exposed triple.

The new triple need not contain either old terminal. Exposure is always
measured relative to the original graph. No order bound or restriction
on repeated contacts is needed.

> **Detour.** Take an inclusion-minimal $R$ containing *any* exposed
> triple. No connected set of vertices of degree at most four in $R$
> can separate two exposed agreeing vertices that it avoids.

In particular, choose the two high members $x,y$ of a triple, with
third member $z$. There are at least two high members since two
exposed lows can be colored differently. Set aside $x,y$ and take
the component of $z$ among the vertices of remaining degree at most
four. **Erase the entire component. There is still a path from $x$
to $y$.** The path must leave the high clique of $x$ through an
original low, since $x,y$ are nonadjacent and highs induce disjoint
cliques.

[Descent and minimality](../proofs/bk9-core/AgreementDetour.lean) ·
[From the triangle to the detour](../proofs/bk9-core/AgreementBypass.lean)

## Turn one side

Shrink $D$ to an inclusion-minimal connected separator $C$.
Call a vertex of $C$ removable if deleting it leaves $C$ connected.
Restoring just one removable vertex $i$ to $R-C$ reconnects $x,y$.
Thus $i$ sees a vertex $u$ in the component of $x$ and a vertex $v$
in that of $y$.

Color $R-C$. **We claim that $u$ has the color of $x$.** If their
colors differ, permute the colors in the component of $x$. Send the
color of $u$ to that of $v$ and the color of $x$ to a color different
from both the colors of $v$ and $y$. Now $x,y$ differ and $i$ sees
a repeated color. Every list on $C$ has at least the internal degree
many colors, and the list at $i$ has an extra color. Color toward $i$
to finish. This contradicts agreement. Likewise $v$ has the color of
$y$. Both conclusions hold for every coloring of $R-C$.

[Lean proof by two transpositions](../proofs/bk9-core/AgreementShore.lean)

## Count the removable vertices

Permute the colors on one side to make $x,y$ different. This coloring
cannot extend, so all vertices of $C$ have degree four in $R$, and
no vertex sees a repeated exterior color. There is just one neighbor
of $i$ on each side by the claim. There is none in any third component,
since we could permute its colors to repeat a color at $i$ without
changing $x,y$. Hence each removable vertex has degree two in $C$.

It follows that $C$ has at least three removable vertices. In fact,
if it has no cut vertex, all its vertices are removable and it is a
cycle. Otherwise two end blocks each supply at least two removable
vertices. An end block consisting of one edge would give a removable
vertex of degree one.

[Lean proof](../proofs/bk9-core/AgreementNarrow.lean)

## What if a contact repeats?

Choose three removable vertices. On the $x$ side, their three
contacts agree with $x$ in $R-C$, and each has lost a neighbor.
If they are distinct we have our triple.

Suppose instead that $u$ occurs twice. It has at most three neighbors
left. If $u$ differs from $x$, it must have at least three, since at
degree two we could recolor it. Thus $u$ was high. If $x$ was high
the [Ore test](AGREEMENT_ORE.md) applies at degrees at most three and
four. If $x$ was low, both have at most three neighbors left and can
be separated. Both cases are impossible.

So $u=x$. But $x$ had already lost a neighbor before we deleted $C$.
It now has at most two neighbors left. No vertex distinct from it
can be forced to agree with it. Consequently **every** removable
vertex sees $x$. Repeating the argument on the other side either
gives the triple or shows that all removable vertices see both $x,y$.

In the latter case, if there are just three, they form the whole
cycle and give a connected triple of common neighbors. If there are
four or more, both $x,y$ were high, so any three common neighbors
form a triangle. Both violate the [overlap test](EXPOSED_AGREEMENTS.md).

[Lean proof](../proofs/bk9-core/AgreementCascade.lean)

## If there are just two low components

Here is a consequence of the detour theorem when all three terminals
are originally high. Suppose the original lows remaining in the
minimal region induce just two components. Then

* each component meets all three terminal **cliques** by an edge,
* each **terminal** has neighbors in exactly one component.

For the first assertion delete one component. The three terminals
remain connected to one another. They lie in three different high
cliques, with no edges between different high cliques. Hence the
surviving low component must reach all three cliques.

For the second, each terminal has degree four in the region by the
[Ore test](AGREEMENT_ORE.md). Its high neighbors form a clique, so
there are at most three of them. Thus each terminal has a low neighbor.
If one terminal saw both low components, their union together with
that terminal would be connected and have remaining degrees at most
four. Erasing it would separate the other two, a contradiction.

Thus this case would require each terminal to have another member
of its high clique reaching the component it misses. The
[Lean proof](../proofs/bk9-core/AgreementTwoLow.lean) only asks for a
cover of the remaining lows by two connected sets. This is equivalent
here, since a connected low set containing all the lows would itself
separate the high terminals.

## How this changes the problem

The [two-component theorem](TWO_BRANCHES.md) gives two edges of a
tree **after grouping** the exterior vertices. The detour theorem
rules out a component that is the sole connection across an actual
separation, once we have minimized over triples. In particular, a
tree of low components linking distinct terminal cliques cannot be
the entire explanation if one of those components separates two
terminals. There must be another route. It may use other high
cliques. This is why the detour does not yet give two separated
connected sets each touching all three terminals directly.

The [fan](DIRECT_CONTACTS.md) supplies a starting triple. The descent
can change the triple, so minimality does not preserve the fan. The
argument also leaves open how to start when there is no known triple.

Run `lake build LowSplit ForcedEdge` and then
`lake env bash verify-agreement.sh` in `proofs/bk9-core`.
