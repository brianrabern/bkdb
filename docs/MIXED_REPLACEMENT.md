# Replacing several edges at once

Let $G$ be a least counterexample to
[Conjecture 12.1](HIGH_CLIQUES.md#2-the-conjecture).
Delete a nonempty set of vertices, leaving $R$.

> **Matching theorem.** Add a matching to $R$. Each endpoint may have
> up to three neighbors left, with no other restriction. An endpoint
> $x$ may even have four neighbors left provided it was high, its
> partner $u$ was low, and $u$ has no neighbor in any original high
> four-clique containing $x$. Then the enlarged graph is four-colorable.

The same coloring separates all the specified pairs. The matching can
have any size and the two kinds of edges can be mixed.
[Lean theorem](../proofs/bk9-core/AgreementReplace.lean)

## The local reason

Consider an original low triangle $D$. Suppose a high $x$ sees at
least two vertices of $D$. If another exterior vertex $y$ sees at
least two, then **every corner seen by $y$ is seen by $x$**.

Indeed, let $w$ be a corner seeing both. Suppose $u$ sees $y$ but
misses $x$, and write $s$ for its other exterior neighbor. In every
four-coloring of the exterior, the two colors at each row are distinct
and the same pair occurs on every row. Otherwise the coloring extends
over the triangle. Comparing the rows at $w$ and $u$ gives $c(x)=c(s)$.
But $x$ has at most three neighbors left. If $s$ is high, this is the
[Ore test](AGREEMENT_ORE.md). If $s$ is low, both have at most three
neighbors left and can be separated. Either is impossible.
[Lean proof](../proofs/bk9-core/AgreementCross.lean)

## Why the matching works

Suppose the enlarged graph contains a five-critical subgraph $H$.
Its maximum degree is at most five. Every high of $H$ was originally
high and retains every old edge to any remaining vertex of $H$.
In fact a vertex using an added edge can be high only in the
four-neighbors-left case, when the new edge goes to an original low.
The high cliques are therefore inherited. Two contacts on a high
four-clique cannot both be new by matching, and the hypothesis at $x$
excludes one new and one old. Hence $H$ is 5-Ore by minimality.

If $H$ is a five-clique, take any missing original edge. The other
three vertices form a connected triple in the original common
neighborhood, since a matching can remove at most one edge among the
three. This contradicts the [overlap test](EXPOSED_AGREEMENTS.md).
An original five-clique is already impossible.

Otherwise take a terminal triangle $D$ in $H$, with nonadjacent high
tips $x,y$ both complete to it. Each tip retains at least two old
contacts, and each corner retains at least one of the two. Each
corner was originally low. Indeed, if it lost a tip edge it was the
low partner on a replacement edge. If it retained both, clustering
prevents it from being high.

The triangle is connected in the original graph. If an internal edge
was added, both its ends retain both old tip contacts. Whichever tip
sees the third corner therefore sees all three. By the
[three-contact theorem](DIRECT_CONTACTS.md) those three corners
form an original triangle after all.

Now apply the local observation in both directions. The tips have
identical original contacts on $D$. Since together they cover $D$,
both see every corner, giving the forbidden five-clique minus an
edge. This handles even the case where both tips used a new edge.

## The center of a fan

Let a high $t$ see a low triangle $Q$, and let $u,v$ be its remaining
neighbors. Let $x,y$ be two distinct high mates of the triangle.
Delete $Q+t$. The mates must agree, and at least one of $u,v$ must
carry their common color. Otherwise we could give that color to $t$
and finish on $Q$.

Suppose $u,v$ are low. Add $ux$ and $vy$ simultaneously. The matching
theorem gives a contradiction unless $u$ already touches a high
four-clique containing $x$, or $v$ already touches one containing $y$.
This holds for **every ordered choice** of the high mates.

In particular, without high four-cliques, **a high with no high
neighbor has at most two contacts in any connected set of lows**.
Three would form the triangle above. The case where $t$ has a high
neighbor remains open.
[Lean proof at the fan](../proofs/bk9-core/AgreementCenter.lean)

Run `lake build LowSplit ForcedEdge` and then
`lake env bash verify-agreement.sh` in `proofs/bk9-core`.
