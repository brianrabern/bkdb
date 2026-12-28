# What survives a vertex shuffle?

[Lean theorem](BookProof.lean) · [Audit](BookAudit.lean) · [Paper before this change](https://github.com/brianrabern/bkdb/blob/769f168/proofs/book/manuscript/paper.pdf)

In [Landon Rabern's partition argument](https://arxiv.org/pdf/1202.5855#page=5),
remove a vertex from a regular component. If a later vertex completes
the same remainder to a regular component, we know its neighborhood.
It has to make up precisely the degrees that were lost. In
[Cranston and Rabern's shuffles](https://arxiv.org/pdf/1305.3526#page=5)
one follows the components as vertices move between parts.

What is left of this argument when the components are neither regular
nor preserved by a move? Suppose a high $x$ leaves a 5-critical graph
$J$. A new critical graph can meet the old remainder in just a *part*
of it. But it needs four edges out of that part. Where can they go?

If every low of $J$ is fixed, the only room comes from the five edges
that went to $x$. So we want to keep two of its neighbors out of the
returning graph. The useful fact about the shuffle is that **holding
one vertex across can prevent a second vertex from being high**. This lets us
choose the two neighbors for many highs at once. The resulting count
will tell us that every low was fixed.

Here is a replacement for the non-Ore endgame in §§9–10. It uses
the trials and first return of §§4–5, the blocked pair of §6 and
the elimination of Ore witnesses in §§6–8. We keep the qualifying
neighbor argument, the fork, density and the strict incidence bound. For
the antecedents of the trials, fork and count see
[Wang, §§6–8](https://arxiv.org/abs/2612.33470).

## What we have to separate

Work on one side of a sink with no Ore witness. A witness is a
5-critical subgraph of this side. In a witness the highs have degree
five and the lows degree four. A high sees all its side neighbors
in the witness. The fixed vertices (nonreleases) are the same
throughout the sink.

Call two fixed vertices *equivalent* if every witness at every
position under consideration contains both or neither. In particular
**the three vertices of a fixed triangle are equivalent**. Indeed if
a witness contains $v$ and misses $z$ on this triangle, the observation
in §6 puts $z$ in a component of the side minus $v$ having just one
contact with $v$. The third vertex of the triangle gives a second.

Consider a nonsingleton component of the graph induced by the highs. The highs form a clique
and belong to one release group. If the group has a blocked member,
§6 gives a pair of highs. Reserve the pair and designate a blocked
end. It sees a triangle of fixed lows. Otherwise the group has $p$
members here and $p-1$ common spares opposite. Call a high in this
second case *active* if it is not an endpoint of a detachable four.
**Its high mate may be such an endpoint.** Only the departing high
has to move.

Here is the part of §9.2 we need. Start anywhere
in the sink and choose one full domain for every carrier admitting
one. Use only exchanges within these domains, the departing high
taking the place of the spare. Different domains are disjoint. Each
chosen carrier has four vertices opposite and a constant set of fixed vertices
here, so its group has constant size. A newly available carrier would
have its domain disjoint from those used. All its members would be
on their original sides. Domain persistence on a walk back in the
sink would make it available at the start.

A fixed vertex outside the carrier *qualifies* if at most $p$ of
the $2p-1$ domain members see it. Each active high has at least
two such neighbors. Indeed for a carrier of order $s$ there are
at least $10-s$ neighbors outside it, fixed by separation. At most
$8-s$ fail the test. Two failures have at least three common domain
neighbors, forming a universal triangle in the carrier enlarged by
these two vertices. By G2 this requires $s+2\le8$. For $p\ge3$
we have $s\ge p+4\ge7$, and even a single failure requires
$s+1\le8$. For $p=2$ every failure sees the same domain triangle,
so G2 bounds all failures together.

**If a spare sees a qualifying vertex, every witness at this
position misses that vertex.** Some member here misses it, by the definition of qualifying.
Apply the trial test of §5 to that member and the spare.

## Use the holds of §4 a second time

**Claim.** There is one position at which, in every witness, distinct
active highs have no equivalent qualifying neighbors.

Fix the equivalence relation using all board positions, once and for
all. Starting with no prescriptions, we will prescribe occupants of
spare places and require certain disabled members to stay here. Consider *all* positions respecting the prescriptions. A
conflict is a pair of groups, possibly equal, in which the claim
fails at some such position. Adding prescriptions can only remove
conflicts. At least one position must always remain.

Suppose $x,u$ are distinct active highs witnessing a conflict,
via equivalent neighbors $z,w$, respectively. Exchange $x$ with a
free spare in its group. Hold $x$ in that place and keep $u$ here.
Now $z$ is excluded from every respecting witness, hence so is $w$.
Thus $u$ can never again be high, since it sees $w$. We call such
a member disabled. Old prescriptions survive the exchange since
$x$ was high and hence could not have been disabled.

For each group subtract the number of disabled members held here
from the number of prescribed spare places. Call the difference its
debt. A group occurring in a conflict has two highs in some respecting
position, hence at most $p-2$ disabled members. **If its debt is
nonpositive, one of its $p-1$ spare places is free.**

First settle conflicts within groups. This adds one prescription
on either side of the same group. All debts remain nonpositive.
For conflicts between groups keep at most one positive debt, of
size one, among groups still occurring in conflicts. If there is
one, use a conflict involving that group and keep its end here.
The other group can supply the spare. If there is none, orient any
conflict either way. A group which drops out can be forgotten,
since the set of possible conflicts only shrinks. Each step prescribes
a fresh spare place, so we finish. This proves the claim.

## Count in the original witness

Suppose a witness $J$ remains. Apply the fork lemma of §10 directly
to $J$. Some high sees two highs (a proof is given below). Write $n$ for the number of
isolated vertices in the graph induced by the highs, $b$ for the number of reserved pairs, $H$ for the number of
remaining highs and $\ell$ for the number of lows. Thus $H\ge3$.
Let $I$ consist of the isolates and the undesignated ends of the
reserved pairs. It is independent. Non-Ore density gives

$$
\ell\le H+2b+n+2.
$$

Mark the three vertices of each designated triangle on behalf of its
owner. Each of the $H$ remaining highs makes two marks. An active
high marks two qualifying neighbors. **If one of these $H$ highs is an endpoint of a detachable
four, it marks its two neighbors inside any one such four.** These are
private to it. Each vertex of the four is low and already has three
low neighbors inside, so it sees at most one high.

Marks of different two-mark highs are disjoint, by privacy or the
claim. Designated triangles meeting at a vertex coincide, as the
two owners leave only two places there for low neighbors. A triangle
with two owners admits no further mark. A triangle with one owner
can receive additional marks from at most one high, by equivalence.
Hence no low gets more than two marks. With $q$ unmarked and $d$
doubly marked lows we have

$$
\ell+d=2H+3b+q,\qquad d\le2b,\qquad H+q\le n+b+2.
$$

In particular $I$ is nonempty. Give each low two places. Charge
one per mark and one if it sees $I$, however many times it sees
$I$. A doubly marked low has two triangle neighbors and the two
highs that marked it, so it misses $I$. Thus no low is overcharged.
Let $r$ be the number of unused places. Each unmarked low leaves
at least one. So does each low with at most one high neighbor,
since the marking highs are outside $I$.

Write $N$ for the low neighbors of $I$. The strict incidence
inequality of Appendix B gives

$$
5n+4b<2(n+b)+|N|.
$$

Consequently

$$
2H+3b+3n+2b+r < 2H+3b+|N|+r=2\ell\le 2H+4b+2n+4,
$$

so **$n+b+r\le3$**. This rules out every detachable four at once.
Its four vertices would leave at least four unused places.

If $q>0$, then $H+q\le n+b+2$ and $n+b+q\le3$ force
$H=3$, $n+b=2$, $q=1$. The three remaining highs form a triangle, and
at most two of them mark on designated triangles. Add one that
does not to $I$. The enlarged set is independent. The added high
misses every doubly marked low, since a high outside the designated
ends seeing such a low must itself have marked it on a triangle.
The same count therefore applies, with each unmarked low still leaving at
least one place. We gain three incidences at a
cost of two on the right of the incidence inequality. This gives
$n+b+q+1\le3$, a contradiction.

Thus every low is marked, and all marks are fixed. The witness
is induced, since an omitted edge requires two releasing lows.

## First return

Release the auxiliary prescriptions. Exchange any active high
$x$ with a spare and stop at the first return of §5. For each
marked neighbor of $x$, some domain member now here misses that
neighbor and can still try $x$ at return. Thus the returning witness
misses both. Write $K$ for this returning witness and $S=V(K)\cap (V(J)\setminus\{x\})$.
First return gives $S\ne\varnothing$, and $S\ne V(K)$ since $J-x$
is 4-colorable. The first-return inequality now gives

$$
4\le |\delta_K(S)|\le 5-2=3.
$$

So no witness remains. Repeat on the other side, preserving the first
coloring by the exchange homomorphism. This proves the degree-nine
step. The higher-degree reduction is unchanged.

## Why some high sees two highs

For completeness, here is the fork argument used above, following
Wang's observation about the low edges. Suppose the highs induce a
matching and isolates. With $h$ highs there are at least $4h$ edges
to the lows. Thus the lows span at most $2(\ell-h)\le4$ edges by
non-Ore density. They cannot be bipartite, since we could color each
part of the high–low division with two colors. Hence they contain
a triangle $T$.

In every 4-coloring off $T$, the two external neighbors at each
vertex of $T$ must receive distinct colors, and the same pair must
occur at all three vertices. Otherwise the three lists of available
colors have distinct representatives. Color the highs with 0 and 1
and the other lows with 2 and 3. A low contact would require three
low contacts, with only one low edge left. The two highs at each
vertex must be matched, since otherwise one component could be
flipped. No pair covers $T$, since a critical graph containing a
five-clique is that clique and has no highs.

Recolor a high touching $T$ with 3. This breaks equality of the three
pairs. The only obstacle is a remaining low edge with both ends
adjacent to that high. Otherwise give 3 to a missed end if needed
and 2 to all other lows outside $T$. Thus every high touching $T$
must see both ends of that edge. There are at least two matched
pairs, giving a low endpoint at least five neighbors, a contradiction.

## Lean

* [ThreeEdges](ThreeEdges.lean) proves the abstract argument about
  debts using only Std. [Exchanges](Exchanges.lean) applies it to
  equality of witness membership. [Pendant](Pendant.lean) proves
  the fixed triangle observation.
* [MarkRows](MarkRows.lean) and [DirectCensus](DirectCensus.lean)
  partition the original highs. [LocalShape](LocalShape.lean)
  supplies the two private marks.
* [Count](Count.lean) proves coverage first, then excludes four lows
  with at most one high neighbor each. It applies the strict bound to
  all lows except double marks, and removes the four in the second
  application. This is the unused-place calculation above in the
  opposite order. [BookEndgame](BookEndgame.lean) finishes the return.
* [BookAudit](BookAudit.lean) checks the unconditional theorem and
  rejects imports of the old path, attachment history and suppression
  arguments. No instance of Conjecture 12.1 is assumed.
