# Degree six and the bipartite side

The aim is to five-colour every triangle-free graph of maximum degree
at most six. **This case is unresolved here.** The endpoint exchanges
below are [formalized in Lean](../proofs/k6-free/Six.lean). The whole-path
count in the second half is a paper argument.

## What Lean proves

Write $d_S(v)$ for the number of neighbours of $v$ in $S$. Among partitions
$(J,R)$ with $R$ bipartite, minimise

$$ e(J)+e(R)-|J|. $$

There is no colourability requirement on $J$. A vertex of $J$ with at
most one neighbour in $R$ can move there, so has at most two neighbours
in $J$. Thus $J$ has maximum degree at most four. Let $H$ be the subgraph
induced by the **highs**, those vertices of $J$ with degree four in $J$.
Break ties by minimising $h=|V(H)|$.

For a high $x$, $d_R(x)=2$ and $R+x$ is not bipartite, since moving $x$
would decrease the cost. For either neighbour $p$ of $x$ in $R$, we can
exchange $x$ with $p$ since $x$ has only one neighbour left on that side.
Here $d_R(p)\ge1$, as an isolated $p$ could not obstruct adding $x$.
The cost change is

$$ d_J(p)-d_R(p)-4\le 2-2d_R(p)\le0. $$

Consequently $d_R(p)=1$, $d_J(p)=5$, the exchange preserves optimality
for the first objective, and $p$ becomes high. All these facts use only
the first objective.

Suppose $x$ has $k$ high neighbours. Triangle-freeness makes all of them
nonadjacent to $p$, so each drops to degree three. Every newly high vertex
other than $p$ is adjacent to $p$. Conversely no old high can still be
high and adjacent to $p$, since it would have gained a neighbour without
losing one. By the second objective there are at least $k$ promotions
besides $p$. Each promoted vertex $t$ was in $J$, nonadjacent to $x$,
and had three neighbours on each side.

Let $q$ be the other neighbour of $x$ in $R$. After the exchange, $q$
has two neighbours on the bipartite side, since it gains $x$ and cannot
see $p$. Thus $t$ cannot see $q$, by the degree-one conclusion applied to
the new high $t$. The two choices give disjoint sets of promotions. So

$$ 2d_H(x)\le |\{t\in J\setminus N[x] : d_J(t)=d_R(t)=3\}|. $$

In a counterexample $J$ cannot be three-colourable. This reduction, the
exchange identity and disjointness are in
[Six.Exchange](../proofs/k6-free/Six/Exchange.lean) and
[Six](../proofs/k6-free/Six.lean). Run `bash proofs/k6-free/verify-six.sh`
to audit and replay the results. The formal inequality excludes neighbours
of $x$. The degree-three condition excludes $x$ itself.

## Counting paths instead of individual promotions (paper argument)

In any partition minimising the first objective, $R$ has maximum degree
two. Moving $u$ from $R$ to $J$ costs $d_J(u)-d_R(u)-1$, negative if
$d_R(u)\ge3$. The two neighbours of a high $x$ are endpoints of the
**same** path $P_x$ of $R$, by non-bipartiteness of $R+x$ and the
degree-one conclusion. This path has even order at least four, since
$P_x+x$ is an odd cycle and the graph is triangle-free. Distinct highs
have disjoint paths. Indeed if two shared an endpoint, exchanging the
first with it would give the second five neighbours in the new $J$.

Call these paths active. Exchanging $x$ with any internal vertex $p$ of
$P_x$ also preserves optimality. It breaks the odd cycle and costs
$d_J(p)-4\le0$. The incoming vertex is high. The same loss and promotion
argument as for an endpoint applies. The path $P_x$ is replaced by
$(P_x+x)-p$, with all other components of $R$ unchanged.

Put $m=|E(H)|$. For each $x$, and each $p\in P_x$, count all triples
$(x,p,t)$ where the exchange promotes $t\ne p$. There are at least
$\sum_x |P_x|d_H(x)\ge 8m$ triples. Associate to a triple the path $D$
of the new high $t$ in the new bipartite side.

1. **$D$ was an inactive path in the original partition.** It is distinct
   from the path of $p$, so is unchanged. Its endpoints $r,s$ together
   with $p$ are precisely the original neighbours of $t$ in $R$.
   If $D$ belonged to an original high $y$, then $y$ must have lost
   high status by adjacency to $x$. Indeed $y$ cannot see $p$ since its
   two original contacts lie in $D$. Now exchange $t$ with $r$. The vertex
   $y$ gains $r$ and cannot see $t$ by triangle-freeness at $r$. It becomes
   high again, but its two contacts $x,s$ lie in different components,
   an impossibility.
2. **No vertex is promoted twice in this count.** Of the three original
   contacts of $t$, only $p$ lies in an active path. This recovers $p$
   and then $x$ uniquely.
3. **Sharing a path costs high-to-low edges.** Suppose two distinct
   triples $(x,p,t)$ and $(x',p',t')$ use $D$. If $p=p'$ they would
   give two simultaneous highs on $D$, impossible. If $t'$ misses $x$,
   then after exchanging $x$ with $p$ it still has degree three in $J$,
   since its original contacts in $R$ are $p',r,s$. Exchange $t$ with
   $r$. Again $t'$ misses $t$ by triangle-freeness at $r$, so $t'$ becomes
   high with contacts $s,p'$ in different components. This proves that
   $t'$ sees $x$, and likewise $t$ sees $x'$. In particular $x\ne x'$,
   because a promotion always misses the departing vertex.

Write $a_D$ for the number of triples using $D$, and $b$ for the number
of paths with $a_D>0$. Each such path uses $a_D(a_D-1)$ distinct edges
from highs to degree-three vertices of $J$, by the last two observations.
Thus $a_D\le4$ and

$$ 2(8m-b)\le\sum_{D:a_D>0}2(a_D-1)
   \le\sum_D a_D(a_D-1)\le4h-2m. $$

In addition $b\ge2m$ by $a_D\le4$, and $b\ge4d_H(x)$ for every high $x$
by distinctness of the paths for a fixed $x$. Each path counted has
at least four vertices. Hence

$$ |R|\ge4\max\{h+2m,\ 9m-h,\ h+4\Delta(H)\}, $$

taking $\Delta(H)=0$ for empty $H$.

## The remaining obstacle

The count is global. A four-critical induced subgraph of $J$ may be
small compared with $R$. One possible next step is to localise the
path count to the vertices that can occur in such subgraphs under
exchanges. A shortcut using a minimum vertex cover of $H$ fails because
a promoted vertex can also see a surviving high. Adding the incoming
vertex to the cover would leave that edge uncovered.
