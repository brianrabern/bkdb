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

Call the vertex replacing $x$ in the shuffle $w$. Count the cut first with
$w$ on one side, then with $w$ on the other. The two cuts need eight
edges between them. At most five can come from $w$. Where do the
other three come from?

**A first return needs at least two releasing lows on the returning
shore.** The holds of §4 let us find a position with at most one in
the entire witness. These two facts suffice for the non-Ore endgame.

This argument replaces the endgame of §§9–10 on this branch.
It uses the common trials of §4, the trial test and persistence of
§5, the blocked pair of §6 and the elimination of Ore witnesses in
§§6–8. The fork, density and strict incidence bounds are still used.
For antecedents of the trials, fork and count see
[Wang, §§6–8](https://arxiv.org/abs/2612.33470).

## Two cuts at first return

Work on one side of a sink with no Ore witness. Let $J$ on $W$ be a
5-critical witness. Highs have degree five, lows four. Every high
releases and uses every side edge. Write $L$ for the releasing lows.
Suppose $x$ is high with a stationary mate and $x\to w$ is a move.
Put $A=W-x$. Assume $G[A]$ is 4-colorable and $w$ has at most three
neighbors in $A$.

Follow a path back, stopping at the first witness $K$ of §5 that
meets $A$, with $A$ and $w$ still here and $x$ across. Write
$S=A\cap V(K)$ and $B=V(K)\setminus(S\cup\{w\})$.

**Every edge from $S$ to $B$ uses a different vertex of $L$.**
Indeed the capacity argument of §5 gives, for $v\in S$,

$$
d_{A\cup\{w\}\cup V(K)}(v)\le d_{G[W]}(v)+\mathbf1_{v\in L}.
$$

We include $w$ even if $K$ omits it. For a releasing vertex the
five-place bound is unchanged. For a fixed vertex $v$, $A-v$ is
connected and contains the stationary mate, which releases and
sees $w$. Adjoining $w$ therefore keeps the connected remainder
used in the fixed-vertex argument. Now if $v$ lost $x$, it sees
$w$ by the reverse trial test. This uses up the place vacated by
$x$. All old neighbors in $A$ still use their places too. Only
$v\in L$ can send an edge to $B$, and then only one.

If $w\notin K$, the proper nonempty shore $S$ needs four such
edges. Otherwise $B$ is nonempty since $w$ needs four neighbors
and has at most three in $A$. Cut off $S$, then $B$. Thus

$$
8 \le |\delta_K(S)|+|\delta_K(B)|
   = 2e_K(S,B)+d_K(w) \le 2|L\cap S|+5.
$$

In general, deleting one vertex $w$ of degree at most $\Delta$
from a $k$-edge-connected graph leaves every nontrivial cut of size
at least $\lceil(2k-\Delta)/2\rceil$, by exactly this addition. The
point of the reverse trial is to identify who can pay for the edges
of this cut in $K-w$.

There is a useful refinement. Count only releasing lows that had
a side neighbor outside $W$ before the move. A release already
using five places inside $W$ cannot pay for an edge to $B$, even
if the witness omitted one of its edges. We can ensure $G[A]$ is
4-colorable independently by choosing $W$ inclusion-minimal among
vertex sets inducing a graph that needs five colors, then taking an
edge-minimal witness on $W$. Thus **two distinct old exits are
necessary** for such a return. The Lean walk accepts any slack set
containing these possible exits.

For the application below **one releasing low is harmless**.
It cannot even prevent $G[A]$ from being 4-colorable, since every
omitted edge of $J$ would need two distinct releasing lows.

## What to hold

Consider a nonsingleton component of the graph induced by the highs.
Its vertices form a clique in one release group. If the group contains
a blocked member, §6 gives a pair of highs. Reserve the pair and
designate a blocked end. It sees a triangle of fixed lows. In all
other such components call a high active if it is not an endpoint
of a detachable four. Its high mate may be such an endpoint.

For a group of $p$ releases with an active high $x$, take any $p-1$
common replacements supplied by §4. Write $D$ for its carrier and
$s=|D|$. Call a side neighbor of $x$ outside $D$ eligible if at most $p$ of
the members and replacements combined see it. It is fixed by separation.

**At least two neighbors are eligible, and every replacement misses
both.** Indeed $x$ has at least $10-s$ side neighbors outside $D$.
They all belong to the witness. If a replacement sees any of them,
every member here sees it by the trial test. This accounts for all
ineligible neighbors. They share a universal triangle in $D$. Use
three members here, or, when $p=2$, use the two members and their
unique chosen replacement. G2 therefore bounds their number by $8-s$.
The forward trial test also gives $N(w)\cap A\subseteq N(x)$, so
**any** of these replacements has at most three neighbors in $A$.

We claim that in some position the active highs in each witness can
mark two eligible neighbors apiece with no repetitions. Start with
no prescriptions. A prescription $(D,x,z)$ holds $x$ across to exclude
$z$. At a respecting position each prescribed group must admit some
set of $p-1$ replacements containing its held vertices and keeping all
its prescribed contacts eligible. No choices are recorded for other
groups. Even for a prescribed group the replacements can be chosen
afresh. If a held $x$ sees $z$, some member here misses $z$ by the
bound of $p$. Its trial with $x$ excludes $z$ from **every** witness.

Consider all respecting positions that keep previously disabled
members here. A conflict occurs when two distinct active highs $x,u$
in one witness have the same eligible neighbor $z$, using any choices
allowed by the prescriptions. Exchange $x$ for an unheld replacement
from its choice. Prescribe $(D,x,z)$ and keep $u$ here. The combined
set of members and replacements of that choice is unchanged, so it
certifies every old prescription in the group and the new one.
Other prescribed groups can reuse their choices. Indeed if a member
here belongs to both, it reads the same carrier. A replacement common
to both lies in both opposite fours, which coincide by rigidity.
Group sizes stay constant since the fixed vertices stay put and
each carrier has four vertices opposite.
We still have a respecting position. Now $u$ is disabled, since a
high seeing $z$ would put $z$ in a witness. No disabled member had
to move. The possible conflicting pairs of groups can only decrease.

Subtract the number of disabled members kept here from the number
held across in each group. A group in a conflict has at least two
highs, hence at most $p-2$ disabled members. If the difference is
nonpositive, an unheld replacement is available. First resolve all
conflicts internal to a group. This keeps every difference nonpositive.
Then allow one difference of one among groups still in conflict.
Whenever there is such a group, use a conflict involving it and keep
its end here. Otherwise orient any conflict either way. Each step
holds a fresh vertex across, so we finish. This proves the claim.

## Count in the original witness

Suppose a witness remains. Let $n$ count isolated highs, $b$ reserved
pairs and $H$ all other highs. Write $I$ for the isolates and the
undesignated ends of the pairs, $i=|I|=n+b$, and $\ell$ for the number
of lows. The fork lemma below gives $H\ge3$. Non-Ore density gives

$$
\ell\le H+b+i+2.
$$

Each of the $H$ highs marks two low neighbors. Active highs use the
claim. An endpoint of a detachable four marks its two neighbors in
that four. These are private since each already has three low
neighbors. Thus the $2H$ marks are distinct. In particular $i>0$,
since otherwise $2H\le\ell\le H+2$.

Give each low two places. Charge one for a mark, one for seeing
$I$ and one for each adjacent designated end if the low belongs to
a designated triangle. Off the triangles only the first two charges
apply. On a triangle each charge uses a different high neighbor and
there are at most two. Every low with at most one high neighbor leaves
a free place. So does every unmarked low outside the triangles.

Let $r$ count free places and $N$ be the low neighbors of $I$.
By the strict incidence inequality of Appendix B,
$5i-b<2i+|N|$. Hence

$$
2H+3b+3i-b+r < 2H+3b+|N|+r \le 2\ell \le 2H+2b+2i+4.
$$

Thus $i+r\le3$. No detachable four can occur, since it would leave
four free places. All marks are therefore fixed. If two lows release,
then $r\ge2$, so $i=1$. Neither low is marked, whence

$$
2H+2\le\ell\le H+b+3.
$$

Since $H\ge3$ and $b\le1$, equality forces $H=3,b=1$. There would
be exactly five vertices of odd degree, impossible.

Thus at most one low releases. Any of the $H$ highs now gives a
move contradicting the two cuts. Applying the side argument twice
and using the usual homomorphism on the opposite side finishes the
degree-nine step. The higher-degree reduction is unchanged.

## Where density still enters

The two-cut lemma only uses the local capacity, the reverse trial,
the degree cap and criticality. Removing density from the next step
requires new information. For example the numbers
$H=3$, $b=0$, $i=1$, $\ell=8$, $|N|=5$ allow six distinct marks,
two unmarked lows, an even number of highs and the strict incidence
bound. These numbers illustrate the limitation of the inequalities.
They do not describe a critical graph.

There is a more specific target than bounding the total number of
lows. It would suffice to find one legal departure with a colorable
old remainder for which at most one old releasing low can send an
edge into $B$ at first return. Lows outside the overlap and contacts
with the replacement are irrelevant. A separate argument would
still be needed to obtain a departure without the fork lemma.
The earlier trial and Ore arguments also use critical density.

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

* [Return.two_cuts](Return.lean) and [Walk.two_lows](Walk.lean)
  prove the lower bound. [ShoreCapacity](ShoreCapacity.lean) includes
  the replacement in the connected remainder.
* [Qualification](Qualification.lean) and [BoardWitness](BoardWitness.lean)
  bound the replacement's degree into the old shore. [Exchanges](Exchanges.lean)
  proves separation with local choices, using [the debt lemma](ThreeEdges.lean).
* [Count](Count.lean) bounds both the number of unmarked lows outside
  triangles and the number of lows seeing at most one high. [BookEndgame](BookEndgame.lean)
  combines this with the two cuts. [BookAudit](BookAudit.lean) checks the
  unconditional theorem. [CompareAudit](CompareAudit.lean) checks that
  the actual degree-nine proof uses these results.
