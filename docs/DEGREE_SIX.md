# Degree six and the bipartite side

The full triangle-free degree-six case remains open here. We have several
five-colouring criteria for finite triangle-free graphs of maximum
degree at most six.

* **Unconditional in Lean.** A counterexample contains two disjoint
  induced odd cycles, all of whose vertices have degree six, with no
  edges between the cycles and at distance two or three.
* **With a published density input.** A counterexample has at least
  **138 vertices**, including **94 of degree six**. Lean checks this
  deduction from [Moore and Smith-Roberge, Theorem 1.6](https://arxiv.org/pdf/2012.01503#page=3).
  Their density inequality is the explicit parameter `DensityFour`
  in [Six.Density](../proofs/k6-free/Six/Density.lean).
* **At every order with the same density input.** A counterexample
  contains two 4-cycles sharing an edge that induce a domino on
  degree-six vertices. Two opposite pairs have exactly two common
  neighbours each in the full graph. See [the diagram and proof](#comparing-runs-on-the-same-cycle).
* **A [bipartiteness test](#a-bipartiteness-test) with the same input.**
  Keep the degree-six vertices having at least five degree-six neighbours.
  If the resulting graph is bipartite, five colours suffice.
* **[Three odd cycles around one vertex](#three-odd-cycles-around-one-vertex)**
  with the same input. In a counterexample two adjacent vertices each
  see three pairwise anticomplete odd cycles of degree-six vertices.
  Both vertices and all their neighbours have degree six.
* **[Five disjoint odd cycles](#four-more-cycles-outside-the-original-cycle)**
  with the same input. Four of the cycles are pairwise anticomplete.
  Their placement relative to the fifth cycle can be prescribed at
  consecutive centres.

Run `bash proofs/k6-free/verify-six.sh` to build, check the statements,
and replay the exported proofs. [SixAudit.lean](../proofs/k6-free/SixAudit.lean)
expands the density hypothesis. All exchanges, path counts, and the
crossing inequality are proved in Lean.

## Choosing the partition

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

In a counterexample $J$ cannot be three-colourable. See
[Six.Exchange](../proofs/k6-free/Six/Exchange.lean) and
[Six](../proofs/k6-free/Six.lean) for the endpoint exchanges.

## Odd cycles and paths

In any partition minimising the first objective, $R$ has maximum degree
two. Moving $u$ from $R$ to $J$ costs $d_J(u)-d_R(u)-1$, negative if
$d_R(u)\ge3$. The two neighbours of a high $x$ are endpoints of the
**same** path $P_x$ of $R$, by non-bipartiteness of $R+x$ and the
degree-one conclusion. This path has even order at least four, since
$P_x+x$ is an odd cycle and the graph is triangle-free. Distinct highs
have disjoint paths. Indeed if two shared an endpoint, exchanging the
first with it would give the second five neighbours in the new $J$.

If a different high touches $P_x$, the contact has degree one in $R$,
so it is one of the two endpoints. The preceding argument rules this
out. In particular, restoring two nonadjacent highs to their paths
gives two cycles with no edges between them.
[Six.Cycle](../proofs/k6-free/Six/Cycle.lean) propagates the endpoint
move around the cycle. [Six.Paths](../proofs/k6-free/Six/Paths.lean)
tracks the connected components.

Call these paths active. Exchanging $x$ with any internal vertex $p$ of
$P_x$ also preserves optimality. It breaks the odd cycle and costs
$d_J(p)-4\le0$. The incoming vertex is high. The same loss and promotion
argument as for an endpoint applies. Every cycle vertex therefore
has degree six. The path $P_x$ is replaced by
$(P_x+x)-p$, with all other components of $R$ unchanged.

Put $m=|E(H)|$. For each nonisolated $x$ of $H$ and each $p\in P_x$, count all triples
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

## Counting degree-six vertices

Write $N$ for the number of triples and $b$ for the number of distinct
destination paths. Let $a_D$ be the multiplicity of a destination.
The $a_D(a_D-1)$ edges in the sharing argument are distinct, both
within the group and across groups. Their high ends all lie in the
nonisolated part of $H$. If that part has $k$ vertices then $k\le2m$,
so the edge budget is $4k-2m\le6m$. Consequently

$$ 2(N-b)\le\sum_D a_D(a_D-1)\le6m,\qquad N\ge8m,\qquad b\ge5m. $$

All $h$ highs and all $N$ promoted vertices have degree six. In $R$
there are $h+b$ disjoint paths with at least four vertices each, all
of degree six. Thus, writing $n_6$ for the number of degree-six vertices,

$$ n_6\ge 5h+N+4b\ge5h+28m. $$

Each path sends at least 18 edges to $J$, since each endpoint sends
five and each other vertex sends four. Inside $J$, the highs and
promotions contribute $4h+3N$ to the degree sum. It follows that
$6|J|\ge18(h+b)+4h+3N$. Adding $6|R|\ge24(h+b)$ gives

$$ 6|V(G)|\ge46h+42b+3N\ge46h+234m. $$

These counts are unconditional. See [Promotions](../proofs/k6-free/Six/Promotions.lean),
[Ledger](../proofs/k6-free/Six/Ledger.lean),
[Count](../proofs/k6-free/Six/Count.lean) and
[Order](../proofs/k6-free/Six/Order.lean). The Lean quantity `links`
counts ordered pairs, so it equals $2m$.

## Inside a four-critical subgraph

Take any vertex-minimal non-three-colourable induced $S\subseteq J$.
It has minimum degree three and maximum degree at most four.
Write $H_S$ for its degree-four vertices and $L_S$ for its degree-three
vertices. Every vertex of $H_S$ is high in $J$ and has all its
$J$-neighbours in $S$.

**The nearby cycles.** There are two nonadjacent members of $H_S$
joined by a path of length two or three in $S$. This is immediate if
some vertex sees two members of $H_S$. Otherwise $L_S$ has minimum
internal degree two. Take an end block of a component of $L_S$ and
colour the rest of $S$ with three colours. The lists left on the block
have size at least the internal degree. They admit no colouring, so
two-connectivity makes all the lists identical with size equal to the
common degree. This follows by giving a vertex a colour absent from a
neighbour's list and greedily finishing toward that neighbour if the
lists differ. Brooks and triangle-freeness exclude common degree at
least three.

Now take two adjacent vertices of the block away from its attachment.
Each has two neighbours inside and one outside, necessarily a high.
The outside neighbours are distinct by triangle-freeness. They have the
same colour by list equality, so are nonadjacent. This proves the
short-path assertion. Restoring the two odd cycles gives the first
criterion. See [Near](../proofs/k6-free/Six/Near.lean) and
[Frame](../proofs/k6-free/Six/Frame.lean).

**A second localization.** Independently of the tie-break by $h$, one can
maximize the size of an independent set $X$ of highs over all first-cost
optima. In any subset $S$ of this $J$, an independent set of degree-four
vertices in $S$ has size at most $|X\cap S|$, since it could replace
$X\cap S$ without touching $X\setminus S$. Thus $J\setminus X$ is
subcubic, and any subset using at most one member of $X$ is
three-colourable by the short-path assertion. A member of $X$ has at
most one neighbour of degree three in $J\setminus X$, or two of them
could replace it.

## Applying the density input

Return to the partition minimizing $h$. Write $s=|S|$, $g=|H_S|$,
$\ell=|L_S|$, and $m_S=e(H_S)$. The published density theorem gives
$3g\ge s+4$ by summing degrees. The theorem applies to a vertex-minimal
obstruction by taking an edge-minimal spanning obstruction. No vertex
can disappear by the minimality of $S$, and adding edges back only
increases the degree sum.

For nonempty independent $I\subseteq H_S$ the kernel argument gives

$$ e(L_S,I)<\ell+2|I|. $$

[Six.Kernel](../proofs/k6-free/Six/Kernel.lean) proves this form of
the [Kierstead–Rabern method](https://arxiv.org/abs/1512.08130)
using the repository's Hall and kernel proofs. A minimal violation
would allow distinct incoming edges for one request per low and two
per high. Bidirecting the remaining edges gives a kernel in every
induced subgraph and permits list extension, contradicting criticality.

If $m_S=0$, use all the highs as $I$. If $m_S=1$, delete one endpoint
of the edge from $I$. The two cases give respectively $2g<\ell$ or
$2g-3<\ell$, contradicting $2g\ge\ell+4$. Thus $m\ge m_S\ge2$.

If $m_S=2$ and $g\le5$, then $\ell\le2g-4$ and
$2e(L_S)=3\ell-4g+4\le2$. Remove a vertex covering the lone low edge
if there is one. The other lows are independent, and the removed vertex
together with the highs is bipartite. Indeed any odd cycle has length
at least five, leaving at least three edges on the highs after one
vertex is removed. This would three-colour $S$, so $g\ge6$ in this case.

## Charging shared paths inside the obstruction

When $m\ge3$, $h\ge3$ and the unconditional counts above suffice.
Suppose $m=2$. Both high edges then lie in $H_S$. Every promotion sharing
a destination sees a nonisolated high, so it belongs to $S$. It has
degree three in $J$ and hence lies in $L_S$. For multiplicity $a\ge2$,

$$ 6(a-1)\le 2a+a(a-1). $$

Charge two units per participating low and one per edge in the sharing
argument. The total satisfies $6(N-b)\le 2\ell+6m$. In particular
$6b\ge84-2\ell\ge92-4h$ and $b\ge10$. This is the step that ties the
global count to $S$. It is proved in [LocalCount](../proofs/k6-free/Six/LocalCount.lean).

| $h$ when $m=2$ | Minimum $b$ | Minimum $n_6$ | Minimum order |
|---|---:|---:|---:|
| 6 | 12 | 94 | 138 |
| 7 | 11 | 95 | 139 |
| At least 8 | 10 | 96 | 140 |

## Following critical subsets through successive exchanges

The next argument starts afresh from first-cost optima. It does not
assume the minimum number of highs. [Six.Track](../proofs/k6-free/Six/Track.lean)
proves the following obstruction at **every order**, using the same
density input to obtain a high edge.

There is an induced odd cycle $C$ of length at least five, with a
distinguished vertex $x$, satisfying all three conditions.

1. Every vertex of $C$ has degree six.
2. For every $p$ on $C$ other than $x$, some vertex $t_p$ outside $C$ has
   degree six and has exactly the same two neighbours on $C$ as $p$.
   We call it a twin of $p$ on $C$. This says nothing about the two
   vertices' other neighbours.
3. For every $p$ outside the closed neighbourhood of $x$ on $C$,
   **all six neighbours of $p$ have degree six**.

In particular, if the degree-six vertices induce a graph without a
4-cycle, the graph is five-colourable. Indeed $p$, its twin and their
two common neighbours form such a 4-cycle. The full obstruction is
stronger. Even one cycle with an exceptional root needs distinct twins
at all the other positions. Two positions with identical cycle
neighbourhoods would allow a two-colouring by deleting one and giving
it the other's colour.

### The invariant

Fix a union $F$ of components of $R$. In a run, each departing vertex
must have degree four in **some current critical subset** of $J$.
Exchange it with any position of its path, provided it misses $F$.
The critical subset may change at every step. The path is disjoint
from $F$ by connectivity, so the components in $F$ stay fixed.

Call a vertex touching $F$ a **candidate** if some such run makes
it an endpoint of an edge between two highs of a single critical
subset. Include the run of length zero. Require all candidates to be
high in the current $J$ and pairwise nonadjacent, even candidates
witnessed by different runs. Start with $F$ empty and choose a triple
$(J,R,F)$ maximising $|F|$ subject to these requirements. The Lean
declarations are `Run`, `Candidate`, `Track` and `terminal`.

Let $S$ be any critical subset of this $J$. Given a high edge of $S$,
at least one end $x$ misses $F$ by independence. Write $C=P_x+x$.
Exchange $x$ with any $p$ on $P_x$, and try to fix the additional
path $U=C-p$.

* A new candidate touching $F$ was high before the exchange, since a run
  fixing both $F$ and $U$ can be prefixed by this exchange to give a
  run fixing $F$. It misses $p$ by privacy of the old paths. It also
  misses $x$, since $x$ stays in $U$ and the two contacts of that future
  high must be in the same component in $F$. So it stays high across
  the exchange.
* A candidate touching $U$ has precisely $U$ as its path when it
  becomes a critical high. If $p$ were the only possible candidate on
  $U$, both requirements would hold for the enlarged set. Indeed $p$ is high just after the exchange and misses
  the old candidates.

This would contradict maximality. Hence **for every choice of $p$**
some further run fixing $F$ and $U$ ends with a different high $t_p$
on $U$ that belongs to a high edge of a critical subset. See
`Track.grow` and `Terminal.alternate`. The two roots see
exactly the endpoints of $U$, so they are twins on the original cycle.
The argument through this point uses only the existence of the high
edge in $S$. The density hypothesis enters when `link_lower` supplies
that edge.

### What disappears and what can come back

At each end of the run the other root lies in the unrestricted side,
with degree at most two there. Otherwise it could be promoted by a
rotation through a common endpoint, contradicting privacy of the path
(`no_rival`). Thus the original $p$ must lose at least two neighbours
during the run, and $t_p$ must gain at least two.

For the two neighbours of $x$ on $C$, the twins are adjacent to $x$.
Both belong to $S$ since $x$ has all its $J$-neighbours in $S$. Each
has degree three in $S$ and in $J$, since the exchange at its position
drops its degree to at most two. **Either endpoint exchange drops
both twins from every new critical subset**, by triangle-freeness at
$x$. See `Terminal.critical`. If a vertex of degree at most two returns
to a later critical subset, that subset must include a new degree-six
neighbour from the original bipartite side outside the fixed components
(`Run.reentry`).

Now take $p$ nonadjacent to $x$ on the path. Both cycle neighbours of
$p$ have twins. Each twin sees $p$ and another vertex of $U$. Neither
can move into the bipartite side while $U$ stays fixed, so these two
distinct twins account for the entire allowance of two neighbours of
$p$ on the unrestricted side in the final state. All other off-cycle
neighbours of $p$ must have left that side during the run. Every
departing vertex has degree six, proving condition 3
(`Terminal.internal`).

## Comparing runs on the same cycle

[Six.Joint](../proofs/k6-free/Six/Joint.lean) strengthens the cycle
condition. In particular, **the degree-six vertices must contain an
induced domino**. It has the following form, with $x,p,q,y$ consecutive
on the cycle and $t,u$ the twins of $p,q$ respectively.

```text
x --- p --- u
|     |     |
t --- q --- y
```

The opposite corners satisfy two equalities in the **whole graph**.

$$
N(x)\cap N(q)=\{p,t\}, \qquad N(p)\cap N(y)=\{q,u\}.
$$

This gives a five-colouring criterion at every order, even when there
are 4-cycles. The hypothesis in `five_of_no_tight_domino` excludes just
the displayed configuration with those equalities. As before the only
external theorem used in that implication is the four-critical density
input. The deduction of the configuration from a critical high edge
in a terminal state needs no density theorem.

### Why the twins are unique

For a cycle vertex $p$ other than $x$, consider the run ending with
$t_p$ high on $U=C-p$. Every outside neighbour of $p$ that sees a
second cycle vertex must remain in the unrestricted side. Moving it to
the bipartite side would join it to $U$. But $p$ has at most two
neighbours left in the unrestricted side at the end of the run. This
proves `LimitTwo` at every such $p$.

To prove uniqueness at $p$, use the bound from a **different run**.
Choose a cycle neighbour $i$ of $p$ with $i\ne x$ and $i$ nonadjacent
to $x$. This is possible on an induced cycle of length at least five.
Let $v$ be the other cycle neighbour of $i$, so $v\ne x$.
The twins $t_p,t_v$ already use up both places at $i$. Any outside
vertex seeing both cycle neighbours of $p$ must therefore be one of
these two. It cannot be $t_v$, since $v$ and $p$ have different
neighbourhoods on the cycle. Thus $t_p$ is the **only** outside
common neighbour, even allowing vertices of lower degree or with
additional cycle contacts. See `unique_copy` and `JointAt.common`.

### Why consecutive twins miss each other

In the final state of the run at $p$, no critical subset contains $p$
since its degree has dropped below three. A neighbour $z$ of $p$ that
also touches $U$ cannot be high while $U$ stays fixed. Otherwise its
path would be $U$ and it would see the same endpoints as $p$, giving
a triangle. Thus $z$ has degree at most three and cannot belong to a
critical subset missing $p$.

Now $t_p$ is high **in a critical subset**, by the strengthened
candidate invariant. It needs all four neighbours on its side to be
in that subset. Consequently it misses every such $z$, including the
twins of neighbouring positions. In the diagram this excludes $tu$.
The common-neighbour equality for $x,q$ excludes $xy$, and the remaining
nonedges follow by triangle-freeness. See `Active.exclude`,
`Active.support` and `JointCycle.domino`.

### Private neighbours and the first drop below three

There are additional simultaneous constraints in `JointCycle`.
Every position and every required twin has a private neighbour of
degree six, relative to the cycle and its required twins.

* Look just before the first neighbour of $p$ leaves. The vertex $p$
  is still high. The departing vertex is high in a critical subset,
  sees no other position, and cannot see any outside vertex with two
  cycle contacts. Such a vertex would either form a triangle with $p$
  or have degree at most two by `no_rival`. For $x$ use its original
  critical high neighbour. This proves `Clean`.
* At the end of the run take the high mate of $t_p$ inside the critical
  subset. It misses the entire original cycle, including $p$, which is
  absent from the subset. It sees no other outside vertex with two
  cycle contacts. Those touching $p$ are excluded as above, and the
  remaining ones meet $U$ twice, so the preceding argument applies
  on the cycle $U+t_p$. This proves `Support`.

[Six.Drop](../proofs/k6-free/Six/Drop.lean) tracks the first step taking
$p$ from degree three to degree two. Just before that step, its departing
neighbour is high in a critical subset. That subset contains $p$ and
hence all three of its neighbours on the unrestricted side. For an
internal $p$, two are the twins of the adjacent positions. Both twins
are lows by the fixed-path argument above. The step removes **all
three lows** from every new critical subset. This works for every
replacement missing $p$, in particular either endpoint of the departing
neighbour's path. The exclusions persist while the path stays fixed
and $p$ stays below degree three.

## The critical subsets before and after the losses

[Six.Compare](../proofs/k6-free/Six/Compare.lean) records a family of
runs on one cycle $C$ from a common initial partition. For every position
$p$ other than the distinguished root $x$, the record includes both
parts of the run split at the first fall from degree three to two
(`Run.locate`). Write

* $I_p,L_p$ for the partition immediately before the fall and $S_p$
  for the critical subset witnessing that step,
* $A_p,B_p$ for the final partition and $D_p$ for a critical subset
  witnessing the high edge at the unique twin $t_p$.

In particular the two observations for a given $p$ are on the same
run. Different positions can use different runs. The only vertices
that change sides in any run have degree six, so **all vertices of
degree at most five agree on their side across all records**.

### Two neighbours on each side

For consecutive non-root positions $p,i$, put
$N_i=N(t_i)\setminus C$. The set $N_i$ consists of the four neighbours
of $t_i$ in $D_i$. Indeed $t_i$ closes $C-i$ and is high in $D_i$.
Now compare this with the run at $p$. Just before the fall, $t_i$
is a low in $S_p$, and one of its neighbours is $p$. It has degree
three even in $I_p$, since a high touching $C-p$ could not be
adjacent to $p$. All other neighbours on that side must therefore
belong to $S_p$. This gives the exact split

$$
N_{S_p}(t_i)=\{p\}\cup(N_i\cap S_p),\qquad
|N_i\cap S_p|=|N_i\cap L_p|=2.
$$

Both vertices in $N_i\cap L_p$ have degree six, since they occur in
$A_i$ on the other run. Neither sees $C-p$, which is a fixed component
of $L_p$, and neither sees $p$ by triangle-freeness. See `Trace.split`.
For an internal position $p$ with cycle neighbours $i,j$, the two pairs
retained in $S_p$ must be different. Otherwise $t_i$ and $t_j$ have
identical neighbourhoods in $S_p$, impossible by criticality
(`Trace.different`).

### A shared neighbour has four prescribed roles

Suppose $w$ outside $C$ sees both $t_i$ and $t_j$ for the two neighbours
$i,j$ of an internal position $p$. [Trace.four_roles](../proofs/k6-free/Six/Compare.lean)
gives the following restrictions.

| Critical subset | Role of $w$ |
|---|---|
| $S_p$ before the fall | High if $w\in I_p$, absent otherwise |
| $D_p$ at the central twin | Absent |
| $D_i$ at the first neighbouring twin | Low, but high in $A_i$ |
| $D_j$ at the other neighbouring twin | Low, but high in $A_j$ |

If $w\in I_p$, it belongs to $S_p$ by the exact split. If it were low,
$p,t_i,w,t_j$ would form a square of lows. Orienting that square around
the cycle gives a list colouring from lists of size two by the kernel
argument, contradicting criticality (`no_low_square`). In every
three-colouring of $S_p-p$, $w$ also has the colour of the departing
vertex. The three neighbours of $p$ must take three different colours
and $w$ sees the two twins (`forced_colour`).

At the central twin, $t_i,t_j$ are both still in $A_p$ and both absent
from $D_p$. So $w$ cannot have three neighbours in $D_p$. At $t_i$,
the vertex $w$ belongs to $D_i$, but $t_j$ does not. Indeed $t_j$
misses $t_i$ by triangle-freeness and sees two vertices of its fixed
path. Consequently $t_j$ uses up the one neighbour $w$ can have in
$A_i$ outside $D_i$. This forces degree four in $A_i$ and degree three
in $D_i$. The argument at $t_j$ is symmetric.

There is a further restriction. No such $w$ can see a third outside
vertex with two contacts on $C$, and $w$ misses $C$ entirely. More
generally this holds if just one of the two contacts served by $w$
is a required twin and the other is any outside vertex meeting $C$
twice. See `Trace.no_third`. In particular **the graph induced by the
required twins has maximum degree at most one**. If a twin saw two
others, it would itself be such a $w$ and would have to miss $C$
(`Family.matching`).

### Disjoint retained pairs

Write $u=t_i$, $v=t_j$, $A=N_i\cap S_p$, $B=N_j\cap S_p$ and suppose
$A\cap B=\varnothing$. Denote the departing high by $h$. In $S_p$
the neighbourhoods of $p,u,v$ are respectively $\{u,v,h\}$,
$\{p\}\cup A$ and $\{p\}\cup B$. Set $H=S_p-\{p,u,v\}$.
[Trace.fork](../proofs/k6-free/Six/Fork.lean) extracts these data from
the three runs. The vertices in $A,B$ and $h$ are five distinct vertices
of $H$.

**A restriction on the order of exchanges.** Consider a component $W$
of $L_p$ containing a missing neighbour of $u$ and one of $v$. These
neighbours may coincide. No active path can be such a component
([Trace.separate](../proofs/k6-free/Six/Separation.lean)). Moreover,
if a run fixing $C-p$ breaks up $W$, a vertex of $A\cup B$ must
leave the unrestricted side in a **strictly earlier** exchange.

To see this, stop just before the first departure from $A\cup B$.
Up to this time $p$ is still present, since it touches the fixed path.
The twins are present for the same reason. Each sees its two retained
neighbours and $p$, and cannot be high by the fixed-path argument.
Suppose a different active path $T$ with root $y$ contains a neighbour
$q$ of $u$. Rotating $y$ out and $q$ in would make $u$ high unless
$y$ sees $u$. Hence $y\in A$. The same reasoning for $v$ forces
$y\in B$ if $T$ meets both neighbourhoods. The contradiction shows
that every such rotation preserves $W$, including the rotation at the
first departure itself. See `Trace.contact` and `Trace.first_departure`.

In particular, if $W$ meets $D_p$, it must have been broken up.
The earlier departing vertex is a **degree-six vertex of $A\cup B$
with no neighbour on $C$ or in $W$**. Its active path was disjoint
from $W$, and it missed $C-p$ by the rule for the run. It misses $p$
by triangle-freeness. Thus if no retained vertex has these properties,
$W$ is disjoint from $D_p$ (`Trace.final_contact`). This applies in
particular when all four retained vertices have degree at most five.

**Five forced two-colour connections.** Criticality gives a
three-colouring of $H$. In every such colouring choose a colour
missing from $A$ for $u$ and one missing from $B$ for $v$. Together
with the colour of $h$ they must exhaust the palette, or we could
colour $p$. Since this holds for every choice, each pair uses two
colours, with only the colour of $h$ in common. Label the vertices
$A=\{a,b\}$, $B=\{c,d\}$ so that $h,a,c$ have colour $X$, $b$
has colour $Y$ and $d$ has colour $Z$.

| Connected in $H$ | Allowed colours | Failure would allow a swap that |
|---|---|---|
| $h,a$ | $X,Z$ | gives $h$ a colour missing from $A$ |
| $a,b$ | $X,Y$ | makes $A$ monochromatic |
| $b,d$ | $Y,Z$ | gives both pairs a second common colour |
| $c,d$ | $X,Z$ | makes $B$ monochromatic |
| $h,c$ | $X,Y$ | gives $h$ a colour missing from $B$ |

The paths may intersect. [Fork.chains](../proofs/k6-free/Six/Kempe.lean)
uses one component swap per row and makes no disjointness assumption
on the paths.

**The local conditions are consistent.**
[Example19.witness](../proofs/k6-free/Six/Example19.lean) gives a
triangle-free vertex-critical four-chromatic graph of maximum degree
four with $p,u,v,h=0,1,2,3$ respectively and pairs $\{4,5\}$ and
$\{6,7\}$. All five boundary vertices are independent and have degree
four. Lean checks a colouring after every single vertex deletion and
rules out a three-colouring of the full graph by branching on colours.
This witnesses the local configuration in $S_p$ only. It provides
neither the surrounding partitions nor any of the three runs.

## The last drop fixes the components at both twins

The distinction between the first and last drops matters. In
[Six.Last](../proofs/k6-free/Six/Last.lean), `Run.finish` works
backwards from the final state. Cut immediately before the **last**
step at which the degree of $p$ on the unrestricted side falls from
three to two. After this step it stays at most two. We keep the same
final partition, critical subset $D_p$ and twin $t_p$ (`Trace.recut`).
Use $I,L,S$ for the partition and critical witness at this new cut.
The retained pairs are now taken in $S$ and may differ from the
pairs at the first drop.

Let $u$ be either neighbouring twin, or more generally any vertex
outside $C$ adjacent to $p$ with a second contact on $C$. At the cut
$u$ has degree three on the unrestricted side and touches $U=C-p$.
Two facts give the restriction.

1. The high $h$ departing at the drop misses $u$ by triangle-freeness.
   Every later departing high also misses $u$. Otherwise its critical
   subset would contain $u$, contrary to `Active.exclude` while $p$
   has degree at most two.
2. If the departing high misses $u$, **its entire active path misses
   $u$**. Otherwise we could rotate to a neighbour of $u$, making $u$
   high while it still sees $p$ and touches the fixed path $U$. This
   contradicts `Active.protect`. Thus $u$ keeps degree three and we
   can repeat the argument.

Consequently the neighbours of $u$ on the unrestricted side are the
same at the cut and at the end. Every component touching $u$ on the
bipartite side stays intact. The component statement holds in both
directions (`Trace.Final.freeze`). No disjointness hypothesis is needed.

**What the final critical subset forces.** The final twin $t_p$
cannot already be high at the cut. Its path would be $U$, forcing
$p$ to have degree at most two by `Active.other`. Since $t_p$ is high
in $D_p$, some neighbour in $D_p$ must come from $L$. Its original
component has to become active, but it misses **both** neighbouring
twins (`Trace.Final.arrival`). This is why the forced move gives no
immediate contradiction to the order of departures.

At the earlier cut, suppose the retained pairs are disjoint and a
component $W$ touching both twins meets $D_p$. Then we can locate
the following steps in order (`Trace.timing`).

1. A retained vertex leaves in a critical exchange whose witness
   contains $p$. In particular $p$ has degree at least three at that
   time. The component $W$ survives this exchange.
2. The component $W$ breaks up.
3. The last drop occurs.

Indeed, $W$ cannot remain a component at the last cut, by the result
above. Apply `Trace.critical_departure` to the prefix ending at that
cut. The critical witness contains the departing vertex's neighbouring
twin and therefore all three of that twin's neighbours, including $p$.
An earlier drop to degree two would have to be followed by a recovery.

### The missing pairs lie on different paths

At the end, $t_p$ is high on $U$. The twin $u=t_i$ misses $t_p$ and
has degree three on the unrestricted side. Rotate $t_p$ to the other
cycle contact of $u$, which lies in $U$. This promotes $u$ to a high.
Its new path $W_u$ has the two missing neighbours $N_i\setminus S$
as its endpoints. It is a component both of the final bipartite side
and of $L$, by the result above. See
[Trace.Final.promote](../proofs/k6-free/Six/TwinPaths.lean).

The corresponding path $W_v$ for $v=t_j$ is disjoint from $W_u$.
If the two paths met, they would coincide. By `Promotion.shared`,
$v$ would then see the source $t_p$, which is impossible.
Thus **a shared missing neighbour is impossible at the last cut**.
Every common neighbour outside $C$ is retained. Two such neighbours
would give $u,v$ identical neighbourhoods in $S$, so there is at most
one (`Trace.common_unique`). This last bound is independent of the cut.

### Three odd cycles around one vertex

Call $p$ a centre if it has degree six, all its neighbours have
degree six, and it has a neighbour on each of three pairwise disjoint
induced odd cycles of degree-six vertices. The cycles must avoid $p$,
have length at least five and have no edges between them.

For every internal $p$, the paths above give two of these cycles,
$W_u+u$ and $W_v+v$. The third is the cycle of the high $h$ leaving
at the last drop. Its path cannot equal $W_u$ or $W_v$. For instance,
$u$ would see both ends of that active path while missing $h$ and
having degree three, contradicting `no_rival`. The three paths are
distinct components of $L$. Outside $U$ each of their three roots
sees only its own path in $L$, and the roots are pairwise nonadjacent
since they all see $p$.

Hence every position of $C$ except possibly the distinguished root
and its two neighbours is a centre. This includes **two adjacent
centres** even if $C$ has length five. Their triples of cycles need
not be disjoint from each other. Under the same four-critical density
input, independence of the set of centres implies five-colourability.
See [Six.ThreeCycles](../proofs/k6-free/Six/ThreeCycles.lean),
`Family.three_at`, `Family.adjacent_centres` and
`five_of_independent_centres`.

## Comparing the cycles at consecutive centres

### Four more cycles outside the original cycle

Under the four-critical density input, a counterexample contains **five
vertex-disjoint induced odd cycles on degree-six vertices**. Four have
no edges between them. In fact, for the same cycle $C$ as above and
each internal position $p$, we can choose four cycles outside $C$
with these additional properties.

* Two have a neighbour of $p$ on them. These are the cycles closed by
  the two neighbouring twins.
* The other two have no contact with $C-p$. We get them from the
  final critical subset $D_p$.

Here is the argument for the second pair. Write $g$ for the number of
highs in $D_p$ and $s=|D_p|$. The density bound gives $s+4\le 3g$.
A high and one of its neighbours have disjoint neighbourhoods of
sizes four and at least three, so $s\ge7$ and $g\ge4$. Of the three or
more highs other than $t_p$, choose two nonadjacent ones. Each closes
its own active path into an induced odd cycle. These two cycles are
disjoint and anticomplete.

Why do they miss the first pair? Consider the path $W$ closed by the
neighbouring twin $t_i$. It is an inactive component in the final
partition at $p$, since a rotation of $t_p$ promotes $t_i$ onto it.
Thus $W$ is disjoint from every active path and no high touches $W$.
Also $t_i$ is absent from $D_p$. A high of $D_p$ cannot see $t_i$
because it needs all four neighbours on its side in $D_p$. Finally,
the only neighbours of $t_i$ on the bipartite side are on $W$ or
$C-p$. This proves the separation
([Trace.mate_apart](../proofs/k6-free/Six/Packing.lean)).

Two adjacent positions satisfy this conclusion relative to the same
$C$. The two choices of four cycles can overlap. The graph-only
five-colouring criterion is `five_of_no_adjacent_packings`.

### What the two exchange histories add

Let $p,i$ be consecutive centres and use the last cuts of both runs.
Write $W$ for the path in $B_p$ closed by $t_i$ and $Z$ for the path
in $B_i$ closed by $t_p$. The two paths are in different partitions.
[Six.Consecutive](../proofs/k6-free/Six/Consecutive.lean) compares
them without assuming that the partitions agree.

* **Ends.** Both ends of $W$ belong to $D_i$, and so neither belongs
  to $Z$. If an end touches $Z$, it is low in $D_i$ with all three
  of its $A_i$-neighbours in $D_i$. Indeed no high in $A_i$ can touch
  $Z$. The reverse statements hold for the ends of $Z$.
* **Intersections.** A shared vertex $w$ must be internal to both
  paths, have degree six and miss $C$ and both roots. It has at most
  two neighbours in each bipartite side. This leaves at least two
  neighbours in $A_p\cap A_i$, each of degree at most three in
  each unrestricted side (`Reciprocal.overlap`).
* **Contacts from both critical subsets.** Suppose $v\in D_p\cap D_i$
  touches both paths. Then $v$ has degree six, misses $C$, and has
  **exactly one** neighbour on each path. In particular two different
  shared vertices cannot have a common neighbour in $D_p\cap D_i$
  (`Reciprocal.double_contact` and `Reciprocal.distinct_contacts`).

For the last assertion, $v$ is low on both sides, so it misses both
roots. For instance $t_i$ is in $A_p$ but absent from $D_p$, and
$v$ needs all three of its $A_p$-neighbours. Rotate $t_p$ to the
position that promotes $t_i$ on $W$. The degree of $v$ on the
unrestricted side stays at least three. Two contacts with $W$ would
now contradict `no_rival`. A contact on $C-p$ would also be impossible.
Rotating $t_p$ to that contact would make $v$ high, with its path
necessarily $W$, forcing two contacts. The vertex $p$ itself is
excluded since it lies in $A_p$ outside $D_p$.

Rotate a second time, replacing $t_i$ by the contact on $W$. This
promotes $v$ onto a further path that was already a component of $B_p$.
If $w$ belongs to both paths, **the same two rotations** promote
every neighbour of $w$ in $D_p\cap D_i$ simultaneously. These
neighbours are independent, so the cycles they close are pairwise
disjoint and anticomplete (`Reciprocal.simultaneous`). The argument
works in either direction. The guaranteed neighbours in $A_p\cap A_i$
need not lie in $D_p\cap D_i$.

### A 150-vertex test of the graph configuration

[Example150.witness](../proofs/k6-free/Six/Example150.lean) shows
that the adjacent centres and even the packings of four additional
cycles do not by themselves give a contradiction. Take the Cartesian
product of a 5-cycle with the graph on residues modulo 30 having steps
$\pm1,\pm3$. This is a triangle-free 6-regular graph with a
three-colouring. For example, colour the 5-cycle in order
$0,1,0,1,2$, add the parity of the residue and reduce modulo three.

Let $C$ be the 5-cycle at residue zero. The cycles at residues
$1,3,29$ witness the centre condition for every vertex on $C$.
Those at $1,3,5,7$ give the four additional cycles. All four residues
are odd, so there are no edges between these cycles. Only the first
two see $C$. This example tests `AdjacentPackings` alone. It provides
no critical-subset witnesses or exchange histories.

## A bipartiteness test

Let $H$ be the subgraph induced by the degree-six vertices of $G$.
Keep the vertices of $H$ with degree at least five in $H$, in **one**
round. If these vertices induce a bipartite graph, $G$ is
five-colourable under the density input. See
[Six.Layers](../proofs/k6-free/Six/Layers.lean), `five_of_bipartite_layer`.

In a counterexample the entire odd cycle $C$ survives. The root sees its
two cycle neighbours, their two distinct twins and a private degree-six
neighbour. Every other $p$ sees its two cycle neighbours and the twin
of at least one of them. At least two more neighbours must leave the
unrestricted side during the run at $p$. Both have degree six and
neither can touch $C-p$, so they are distinct from the twin already
counted. Every required twin also has degree at least four in $H$, by
the two cycle neighbours and the two vertices in the opposite side
of the split above.

### Remaining gap

We have not forced the two paths from consecutive positions to meet.
Even when they do, the two neighbours guaranteed on both unrestricted
sides might be absent from one or both critical subsets. In that case
the simultaneous promotions above may have no vertices to promote.
The general degree-six case remains open.
