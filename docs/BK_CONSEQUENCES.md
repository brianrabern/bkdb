# Colour classes and large independent sets after BK

There are two different results here. Section 1 uses the ordinary BK theorem.
Sections 2–6 generalize the independent-transversal argument from the earlier
[sharp independence proof](../proofs/sharp-independence/sharp-independence.tex).
They do not use the nine-colour contradiction.

| Result | Status |
|---|---|
| Criterion for prescribing one colour class, degree cap at least 10 | Lean, [AllDegrees](../proofs/bk9-core/AllDegrees.lean) |
| $n\le (D-g)\alpha$ for $D\ge 6g+3$ and $\omega\le D-g$ | Lean, [Independence](../proofs/sharp-independence/Independence.lean) |
| Failure at $D=6g+2$ for every positive gap $g$ | Lean, same file |

## 1. Which sets can be a colour class?

Let $\Delta(G)\le D$, $D\ge10$, and let $J$ be independent. Suppose every
degree-$D$ vertex outside $J$ has a neighbour in $J$. Then

> $J$ is exactly one class in a proper $(D-1)$-colouring if and only if
> $J$ meets every $(D-1)$-clique.

Necessity follows because a clique of that order uses the whole palette.
For sufficiency, $G-J$ has maximum degree at most $D-1$ and contains no
$(D-1)$-clique. Apply BK there and reserve one colour for $J$.
The formal proof extracts [Bridge.prescribed](../proofs/bk9-core/Bridge.lean)
from the induction step. The public theorems are `BK9.colour_class_iff`
and `BK9.monochromatic_extension`, with $k=D-1$.

* If $\omega\le D-2$, **every** maximal independent set can be a class.
  Thus any independent set can be given one colour, by extending it to a
  maximal one. Every maximum-weight independent set for strictly positive
  vertex weights can itself be a class.
* The clique hypothesis matters. Give each vertex of a $K_{D-1}$ two
  private leaves. All leaves together are the unique maximum independent
  set, and they miss the clique. This graph has maximum degree $D$.
* The degree threshold matters even when $\omega\le D-2$. Give each vertex
  of $C_5[K_3]$ one private leaf. The leaves are a maximal independent set.
  If they all got one colour in an eight-colouring, the 15 old vertices
  would have seven colours, each usable at most twice.

**A test for fractional equality.** Suppose $\omega\le D-2$ and
$\chi_f=D-1$. Take an optimal fractional-colouring dual weight $w$, normalized
so every independent set has weight at most one and $w(V)=D-1$.
Every maximal independent set then has weight exactly one, since it occurs
in a colouring with $D-1$ classes. The same holds on the positive support,
by extending sets through zero-weight vertices. In particular, a graph
with $n=(D-1)\alpha$ under these hypotheses must be well-covered.
A useful next test for a proposed fractional extremizer is to solve these
equalities on its support. The argument alone does not prove a fractional gap.

## 2. The sharp 5/6 independence bound

Write $n=|V(G)|$, $\alpha=\alpha(G)$ and $\omega=\omega(G)$. Let $g\ge1$
be an integer. The Lean theorem `BK9.sharp_independence_gap` says

$$
 \Delta(G)\le D,\quad D\ge6g+3,\quad \omega\le D-g
 \quad\Longrightarrow\quad n\le (D-g)\alpha.
$$

For example, $D=15$ and $\omega\le13$ give $n\le13\alpha$. The theorem
holds on any finite vertex type (`BK9.independence_gap_finite`).
Equivalently, for $D\ge9$ the checked bound
`BK9.independence_clique_degree` is

$$n\le\max\{\omega,\lceil(5D+3)/6\rceil\}\alpha.$$

For the forward implication put $m=\max\{\omega,\lceil(5D+3)/6\rceil\}$
and $g=\max\{1,D-m\}$. Then $m\ge5g+3$ and $\Delta\le m+g$, so apply
the gap theorem with cap $m+g$. Conversely $D\ge6g+3$ gives
$\lceil(5D+3)/6\rceil\le D-g$.

Apply this to every nonempty induced subgraph with the same cap $D$.
The Hall ratio, the maximum of $|V(H)|/\alpha(H)$ over these subgraphs,
satisfies the same bound. In particular it equals $\omega$ whenever
$\omega\ge\lceil(5D+3)/6\rceil$. This is an unweighted result.

**Scope.** The same expression appears in the
[Cranston–Rabern conjecture](https://arxiv.org/pdf/1404.6550)
for the chromatic number of vertex-transitive graphs. Here the graph
is arbitrary. The conclusion controls the size of an independent set.
The [weighted and fractional versions](FRACTIONAL_GAP.md) fail for every
gap from two on, even in regular graphs.

**Sharpness.** $K_{D-g}$ gives equality (`BK9.gap_equality`).
At $D=6g+2$ take $C_5[K_{2g+1}]$. It is $D$-regular with clique number
$4g+2$, independence number two and $10g+5$ vertices, one too many for
$\alpha(D-g)$. See `BK9.gap_obstruction`. Thus $6g+3$ is the least
degree threshold that works for each positive gap.

## 3. Minimum counterexample and choice of cliques

Set $m=D-g$, $c=2g+1$, $L=m-g$, $d=L-2c=D-6g-2$. We work with
$d\ge1$, so $D=L+c-1=3c+d-1$. Suppose $G$ is a smallest failure of
$n\le m\alpha$ under the caps $D,m$. Deleting one vertex gives
$n=m\alpha+1$. Deleting the closed neighbourhoods of two nonadjacent
vertices and putting them back into an independent set gives
$|N[x]\cup N[y]|\ge2m+1$. Thus they have at most $c$ common neighbours.

Call maximal cliques of size at least $L$ big. Every outside vertex sees
at most $c$ members of a big clique, by pairing it with a missed member.
Two distinct big cliques intersect in at most $c$ vertices. If they met,
their union would have size at least $2L-c>D+1$, impossible.
A member of a big clique of size $L+j$ has at most $c-j$ external neighbours.

Let $B$ be the union of the big cliques and $U=V-B$. Choose a maximum
independent set $A$ maximizing $|A\cap U|$, then maximizing the sum of
$q(x)=|N(x)\cap B|$ over $x\in A\cap U$. Choose as many big cliques
$R$ as possible, each meeting $A$, so that after deleting their union
each selected clique has at least $L$ vertices avoiding the remaining
set $A'$. Denote the remaining graph by $G'$ and the number of neighbours
of $x$ in the deleted union by $e(x)$.

For each selected clique $Z$ write $|Z|=L+j_Z$. Its **available** vertices
are those with no neighbour in $A'$. Write their number as $L+k_Z$.
Thus $0\le k_Z\le j_Z\le g$. There are $j_Z-k_Z$ unavailable vertices.
We retain both parameters throughout.

## 4. Two extension estimates

For $A_0\subseteq A'$ and one or two new vertices $X$ in $G'$ disjoint
from $A_0$, suppose $A_0\cup X$ is independent. Try to extend it by
one representative from each selected clique, using available vertices
that also avoid $X$. Keep the availability test against **all** of $A'$,
even when $A_0$ is smaller.

**Full extension.** On failure some $S\subseteq R$ with $s=|S|\ge2$ satisfies

$$
 \sum_{x\in X}\sum_{Z\in S}|N(x)\cap Z|
 \ \ge\ 2c+ds+\sum_{Z\in S}(j_Z+k_Z). \tag{1}
$$

Indeed, delete the edges within each candidate class. The
[transversal lemma](../proofs/sharp-independence/BK9/Transversal.lean)
gives a nonempty family $S$ with a set $Y$ of at most $2(s-1)$ candidates
from those classes dominating all their candidates by cross-clique edges.
A single class cannot be empty since $L>2c$. For $s\ge2$ the lemma also
gives a member of $Y$ in every class. Hence $Y$ can dominate at most
$2c(s-1)-\sum_{Z\in S}j_Z$ vertices. Subtract this from the original
$sL+\sum_{Z\in S}k_Z$ available vertices to get (1).

**One omission.** If even an extension omitting at most one class fails, then

$$
 \sum_{x\in X}e(x)\ge4c+ds\qquad\text{for some }s\ge2. \tag{2}
$$

Take a largest partial independent transversal. Merge two missed classes,
deleting edges internal to their union, and keep just this merged class
and the represented classes. A full transversal would improve the original
one. The other classes already admit a full transversal, so the distinguished
class version of the lemma gives a dominated family containing the merged
class. Expand it. There are now $s$ classes and at most $2(s-2)$ dominators,
each with at most $c$ cross-clique neighbours. This gives (2) by subtraction
from $sL$. See [Partial](../proofs/sharp-independence/BK9/Partial.lean)
and [BigCliques](../proofs/sharp-independence/BK9/BigCliques.lean).

**Consequences for exchanges.** The set $A'$ dominates $G'$. Otherwise an
undominated vertex outside $A'$ could be added. Full extension must fail
by maximal size, so (1) gives $e>c$. Thus the vertex lies in $U$, since
any remaining member of $B$ has at most $c$ external neighbours.
By $D<4c+2d$ one omission suffices, preserving maximum size and increasing
$|A\cap U|$, a contradiction.

Let $P_u$ consist of $u\in A'$ and the vertices of $G'-A'$ with sole
neighbour $u$ in $A'$. These private sets are disjoint. If $P_u$ is a
clique then $|P_u|<L$, since otherwise we could add a maximal clique
containing it to $R$. Its vertices in $P_u$ would all be available
after removing $u$ from $A'$.

A nonadjacent pair $x,y$ in $P_u$ can replace $u$. Full extension would
increase the size of $A$, so (1) holds. If $e(y)\le c$, then $e(x)>c$
and $x\in U$. Also $e(x)+e(y)\le D-1+c<4c+2d$, since $x$ sees $u$.
With one omission we get a maximum independent set. Comparing the two
objectives in order forces

$$
 y\in B,\qquad u\in U,\qquad q(x)\le q(u). \tag{3}
$$

Indeed, we gain $x$ in $U$ and can lose only $u$ there. In particular
$P_u\cap B$ is a clique. See [Exchange](../proofs/sharp-independence/BK9/Exchange.lean).

## 5. The charge for a failed exchange

The key is to use **the number of unavailable vertices** as well as the
size of each clique. Give every edge from $G'$ to $Z\in R$ the value

$$
 \rho_Z=2g-j_Z-k_Z=2(m-|Z|)+(j_Z-k_Z)\ge0.
$$

Write $C(x)=\sum_{Z\in R}\rho_Z|N(x)\cap Z|$. The first expression
for $\rho_Z$ complements the surplus in (1). The second will let us
sum the charges using the degree bound at $A'$.

Suppose $x\in P_u-\{u\}$ fails full extension when replacing $u$ alone,
or with a second vertex having $r$ contacts in the selected cliques.
Take $r=0$ for a singleton. Put $t=\sum_{Z\in S}|N(x)\cap Z|$ and
$H=\sum_{Z\in S}(j_Z+k_Z)$ for the family in (1). Then $t+r\ge2c+ds+H$.
Since $x$ sees at most $c$ vertices in each clique,

$$
 C(x)\ge(c-1)t-cH\ge c(2c+ds-r)-t\ge c(L-r-1). \tag{4}
$$

The last step needs $t\le c(1+d(s-1))$. For $s=2$ use $t\le2c$.
For $s\ge3$ use $t\le D-1=3c+d-2\le c(1+2d)$.

**Private set estimate.** Write $P=P_u$, $p=|P|$, $E=(p+1-L)_+$,
$W=P\cap B$. We claim

$$
 \sum_{x\in P}C(x)\ge ELc. \tag{5}
$$

Assume $p\ge L$, so $P$ has a nonadjacent pair. Since $P\subseteq N[u]$,
we have $p\le L+c$ and $q(u)+p\le L+c+|W|$.

*Suppose $u\in B$ or $W$ is empty.* Every endpoint $x$ of a nonadjacent
pair has $e(x)>c$ by (3), hence lies in $U$. Replacing $u$ with $x$
alone must fail full extension. Otherwise the first objective improves
if $u\in B$, and if $W$ is empty we have $q(x)>c\ge q(u)$.
Pick one such $x$. By (1), $e(x)\ge2c+2d$. Within $P$ it misses at least
$p-1-D+e(x)\ge p-2c+1$ other vertices, each of which also fails alone.
Use (4) on those vertices with $r=0$.

*Suppose $u\in U$ and $W$ is nonempty.* Take any $v\in W$ with big
clique $Z$, and set $a=|P\cap Z|$, $r=e(v)$. Since $u$ sees all of
$P\cap Z$, $a\le c$. Outside $Z$, vertex $v$ sees $u$ and $r$ vertices
of selected cliques. Thus $r<c$ and $v$ misses at least $p-a-c+r$
members of $P$. Apply (4) to each such vertex paired with $v$.

If $a=c$, then $W\subseteq Z$. Otherwise a member of $W$ in another
big clique would have $c$ neighbours in $Z$ as well as $u$ outside
its own clique. Choose any missed member $x$, which exists since
$p>2c$. Equations (1) and (3) give

$$
 2c+2d\le e(x)+r\le q(u)+r\le L+2c-p+r.
$$

Thus $p+d\le 2c+r$, so $p+2\le L+r$.

**Finishing (5).** In both cases we have $N\ge p-a-c+r$ distinct
vertices each contributing at least $c(L-r-1)$, taking $a=c-1$ for
the singleton case. We need $N(L-r-1)\ge EL$.

* If $a<c$, then $N\ge E+r+1$ and $E+r+1\le2c+1\le L$.
  Hence $(E+r+1)(r+1)\le L(r+1)$, as required.
* If $a=c$, then $N\ge E+r$ and $E\le r-1$. Thus
  $(E+r)(r+1)\le2r(r+1)\le rL$.

This proves (5). The entire calculation is in
[Charge](../proofs/sharp-independence/BK9/Charge.lean).

## 6. Summing over disjoint private sets

Put $E_u=(|P_u|+1-L)_+$. Count closed neighbourhoods of $A'$ in $G'$.
Each vertex is counted at least twice if we also count its private
set membership. As $D+L=2m$, we obtain

$$
 2|G'| \le \sum_{u\in A'}(|P_u|+1+\deg_{G'}u)
 \le 2m|A'|+\sum_{u\in A'}E_u-\sum_{u\in A'}e(u).
$$

Now $|G'|=m|A'|+1+\sum_{Z\in R}(m-|Z|)$. Each of the $j_Z-k_Z$
unavailable vertices of $Z$ has an edge to $A'$. Consequently

$$
 \sum_{u\in A'} E_u
 \ge 2 + 2\sum_{Z\in R}(m-|Z|)+\sum_{u\in A'}e(u)
 \ge 2 + \sum_{Z\in R}\rho_Z.
$$

But each selected clique sends at most $(L+j_Z)(c-j_Z)\le Lc$
edges into $G'$. By disjointness of the private sets and (5),

$$
 Lc\sum_{u\in A'}E_u\le\sum_{x\in G'} C(x)\le Lc\sum_{Z\in R}\rho_Z,
$$

a contradiction. This completes the proof for every $g\ge1$.
See [IndependenceBound](../proofs/sharp-independence/BK9/IndependenceBound.lean).

**Verification.** The [audit](../proofs/sharp-independence/Audit.lean)
checks the threshold cases $(g,D)=(2,15),(8,51)$ as well as the general
statements. The exported proofs passed the Lean kernel, Lean4Lean
and Nanoda with only the three standard axioms. The earlier
[finite search](../research/check_independence_gap.py) used clique sizes
alone and fell short at $(8,51)$. The proof above uses no enumeration
of gaps or numerical certificates.
