# Colour the crowded part first

[Hall lemma](ReverseHall.lean) · [Criticality](TreeRequests.lean) · [Counting](TreeCount.lean) · [Dependency audit](CompareAudit.lean)

Let $G$ be a 5-critical graph on more than five vertices, with degrees
four and five and no separating pair. Write $H$ for its degree-five
vertices, and $P$ for the union of the four-cliques of degree-four
vertices. Then

$$
|P|+4\le 2|H|.
$$

The Lean statement `packed_count` uses the existing `Core` hypotheses,
including that the highs induce disjoint cliques. The argument below
doesn't need the clique condition or the stronger cut assumption from
[the reduction](CUTS.md).

The [cycle argument](CYCLE_PACKING.md) uses the same matching when
a component makes two requests and only one of them can be assigned.

## Why reverse Hall?

Remove $P$, leaving $R$. Every edge in $R$ asks for different colours
on its ends. Each component of $P$ is a tree of fours and asks for
two different colours among its contacts in $R$. Satisfying that
one request suffices to colour the whole tree, by the
[common list argument](FOURS.md).

It is tempting to match the requests to two places at each vertex of
$R$. But if some requests have too few neighbours, why should that
help? The useful observation is that we can take a colouring of the
crowded part from criticality. Only the requests that meet the
remaining vertices need places.

**Local inequality.** Every nonempty $X\subseteq R$ meets more
than $2|X|$ requests, counting each request once.

**Proof.** Write $r(X)$ for the number met. Suppose $r(X)\le 2|X|$.
Among the nonempty subsets of $X$, choose $Y$ minimizing $r(Y)-2|Y|$.
The empty set does no better. For $Z\subseteq Y$ we have

$$
r(Y)-r(Y\setminus Z)\le 2|Z|.
$$

The left side counts precisely those requests meeting $Y$ whose
choices in $Y$ all lie in $Z$. Thus Hall matches every request
meeting $Y$ to one of two places at a vertex of that request in $Y$.

Delete one vertex of $Y$ and four-colour the rest of the original
graph. Retain the colours on $R\setminus Y$ and on all trees missing
$Y$. Each retained tree still has exactly the same boundary
colours. We need only the forward direction of the extension test.

For each matched request draw an arrow from its assigned vertex to
another vertex of the request. There are at least two choices of
vertex in each request, by 2-connectivity and the existence of at
least two highs. Minimize the number of five-cliques in the resulting
undirected graph on $Y$. A five uses all ten places internally. It
cannot consist of original edges alone, by criticality. A tree giving
one of its arrows has a third contact by the absence of a separating
pair. Redirect to that contact. This destroys the five and cannot
make another, by the [one-arrow lemma](MixedSlots.lean).

Now colour $Y$, respecting the arrows and keeping the prescribed
colours. A vertex receiving at most one arrow from the remaining
vertices can be coloured last. If none exists, all remaining arrows
stay inside and every vertex has degree at most four. Brooks applies.
The recoloured trees now extend and we have four-coloured $G$, a
contradiction. $\square$

## The count

Let $t$ be the number of removed trees and $b$ the number of edges
leaving them. Apply the local inequality to all of $R$. Then

$$
2|R|+1\le e(R)+t,\qquad 2e(R)+b=4|R|+|H|.
$$

Hence $b-2t+2\le |H|$. A tree of $k$ fours has $4k-2(k-1)$
exits. Each bridge costs two exits and merges two requests into
one, so $b-2t=|P|/2$. This proves the claim.

The same calculation works for any induced forest of low fours.
It leaves a factor of two even on the vertices counted and does
not yet bound the other lows. The full BK proof still uses critical
density.
