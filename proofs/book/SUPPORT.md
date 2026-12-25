# Separating supports by adding holds

**Later reduction.** [Reading the labels from one partition](CARRIERS.md)
constructs the labels and proves the large-carrier count.
[Count the vacancy twice](VACANCY.md) handles five and six with a
uniform score. [`SuppliedInput`](Supplied.lean) gives the remaining
hypotheses without assuming vacancy routes.

The first step is to fix a family of **full** partitions with enough
direct exchanges. Then putting more restrictions on the family can only
remove conflicts. This observation lets us keep every hold we make.

The selection argument below replaces the matching and directed trails
in [Wang, Theorem 5.5](https://arxiv.org/pdf/2612.33470v1). It gives the
two separation conclusions on a nonempty family of full states. Its
hypotheses differ from Wang's. In particular, obtaining the supply of
direct exchanges **before** selection is a separate problem.

## One maximum

Give each vertex an index. A hold prescribes a sign for a vertex.
Write $d_i$ for the number of positive holds of index $i$ minus the
number of negative ones. Require $|d_i| \le 1$ everywhere.

Assume the empty set is feasible. A conflict is a pair of unheld
vertices. Adding holds can only remove conflicts. We may prescribe
opposite signs to the ends of any conflict in either order whenever
the new counts satisfy the bound.

**Claim.** Some feasible balanced set has no conflict.

Call an index live if it occurs at an end of a remaining conflict.
Take a largest feasible balanced set of holds for which, on the live
indices, the differences have the form

$$d_i=\mathbf 1_{i=a}-\mathbf 1_{i=b}.$$

Either index may have ceased to be live. Initially take $a=b$.
Suppose a conflict remains.

* If an end of index $a$ occurs, give it a minus and the other
  end a plus. This replaces $a$ by the other index.
* Otherwise, if an end of index $b$ occurs, reverse the signs.
  This replaces $b$ by the other index.
* Otherwise all live differences vanish. Prescribe any conflict
  either way, taking its two indices for the new $a,b$.

The formula holds on all previously live indices, so balance holds
there. The other differences are unchanged. The prescription is
therefore feasible, and no new index becomes live. This contradicts
maximality. ∎

[Holds.avoid](HoldSets.lean) needs no matching, order on conflicts,
or record of the edges used to obtain a set.

## Why one exchange suffices

Work with a fixed nonempty family of filled primary minima. A vertex
is releasable if deleting it lowers the cost of its side by five. Its
opposite neighbours form a four-clique, its **support**. Call an edge
**bare** if no five-clique contains it. A bare neighbour of a release
must be on the same side.

Require every held vertex to have some opposite held neighbour on a
bare edge. This makes held vertices unreleasable. Require also that
some partition of the family respects the holds. For either side,
declare a bare edge a conflict if

* its ends are releasable together there, or
* each end is freely releasable there, possibly in different partitions.

Here “free” is a fixed tag on a release, supplied by the local geometry.
Both tests use only partitions respecting the current holds.

To send $x$ from $X$ to $Y$ and keep $y$ on $X$, take the witness for
$x$. The bare edge forces $y$ onto $X$. Suppose we have a set $R$ of
support vertices, any of which can be swapped with $x$ within the
original family. Cover the indices of $R$ and $x$ by a set $D$. Let
$P$ be **all** vertices of $X$ with indices in $D$. The local condition
[`Room`](Support.lean) is

$$|P|+|D| \le |R|+1.$$

Count the holds **after** prescribing $x,y$. If all of $R$ were held
on $Y$, there would be at least $|R|+1$ holds there with indices in
$D$, counting $x$. On $X$ there are at most $|P|-1$, since $x$ has
left. The difference exceeds $|D|$. Hence we can swap with an unheld
partner. The new pair protects itself and all old holds survive.

The same count works after selection. If $p$ releases with indices in
$D$ share the pool $R$, the set $T$ of unheld partners satisfies

$$|T| \ge p + |R| - |P| - |D| \ge p-1.$$

Each member of $T$ works for each of the releases, one swap at a time.
See [System.spares](Separation.lean). For $p=1$ the last inequality
alone gives no partner.

## From bare edges to supports

In a full primary minimum, a four-clique on the opposite side meeting a
release support equals it, by the existing nonoverlap lemma applied
after deletion. A five-clique through two adjacent releases must meet
the opposite side. Hence different supports would give a bare edge.
[System.separate](Separation.lean) rules this out simultaneously in all
surviving partitions. This also works for highs in different witnesses.

For free releases witnessed in different partitions, assume the carrier
properties in [Labels](Labels.lean). If two adjacent potentials have
different carriers, separation forces a five-clique through them. Its
opposite occupants at the two witnesses form disjoint nonempty subsets
of the other three vertices. One set is a singleton. The special-pair
bound then leaves at most three vertices of that carrier outside the
five, but the other witness puts four there. Equal carriers give
adjacency by universality. This is the geometric argument of Wang's
Lemma 5.1, formalized separately from the selection.

## Where to get room

The [initial supply argument](SUPPLY.md) now formalizes the
minimization step with no marks. It gives the estimates below from
local facts about carriers and vacancy exchanges. Constructing those
data in every minimum counterexample remains open on this route.

For a free release with label of order $s\le7$, take all indexed
opposite occupants. With no marks, `Rows.supply` gives
$|R|\ge |P|+7-s$. The index is single except at a split six, where
both indices are counted. The table lists the estimates needed.

| Case | Bound on the original pool | Number of indices | Guaranteed unheld choices |
|---|---|---:|---:|
| Free, order 5 | $\lvert R\rvert\ge\lvert P\rvert+2$ | 1 | $p+1$ |
| Free, ordinary 6 | $\lvert R\rvert\ge\lvert P\rvert+1$ | 1 | $p$ |
| Free, split 6 | $\lvert R\rvert\ge\lvert P\rvert+1$ | 2 | $p-1$ |
| Free, order 7 | $\lvert R\rvert\ge\lvert P\rvert$ | 1 | $p-1$ |
| Free, order 8 | $\lvert P\rvert\le2,\ \lvert R\rvert\ge3$ | 1 | $p$ |
| Realized optional triple | $\lvert P\rvert=1,\ \lvert R\rvert=2$ | 1 | $p$ |
| Paired universal members | $\lvert P\rvert=\lvert R\rvert$ | 1 | $p-1$ |

At order eight `Eight.supply` uses a missing pair on the releasing
side and at most one anchored occupant opposite.
At order seven the stronger tip count there would improve the table.
The optional exchange stays in its triple. Paired swaps preserve counts
by exchanging members of the same index. Free replacements preserve the score by `Rows.score_swap`.

The proof of separation needs no filling under newly imposed holds.
One still has to justify the initial family, its index assignments and
the exchanges for the repository's primary cost. In particular, the
table cannot by itself supply the stronger choices in a sink, including
the exceptional split six in Lemma 5.7. The remaining interface is
[`GeometryInput`](Construction.lean).
