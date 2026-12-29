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
§§6–8. The [bridge coloring](PERSISTENCE.md#precolouring-two-vertices-outside-a-tree)
removes critical density from §5. [Choosing the triangle](PEEL.md)
removes it from the Ore argument in §§6–8. The non-Ore argument
still uses the fork, density and strict incidence bounds.
For antecedents of the trials, fork and count see
[Wang, §§6–8](https://arxiv.org/abs/2612.33470).

There is now a [separate density-free reduction](THREE_ENDS.md)
for the two exits. In a least counterexample to Conjecture 12.1,
deleting any vertex leaves a 3-edge-connected graph. The reduction
also applies to the immediate four-clique below.

The [projection theorem](FIXED_SUPPORT.md) compares arbitrary positions
in a sink. The fixed parts of inclusion-minimal witness supports form
an antichain. In the immediate case even replacing both ends of the
artificial edge cannot realise the smaller graph while keeping the
other vertices in place.

[Watching just the mate](ROOTED_CUT.md) gives a different necessary
condition for a return. The mate needs two edge-disjoint routes out
of the old witness even after the forbidden fixed components are deleted.

For a [row with two offers](REPLAY.md), compare the parts of the
old witness retained on two different returns. If both returns have
at most three exits these parts are nested. Replaying the same moves
forces four exits inside at least one returning support, regardless
of the number of exits in the original witness.

[What moves in a vertex shuffle?](SINK_INVARIANT.md) gives a static
criterion for the minimal obstructions. The number of fixed vertices
short by one neighbour is conserved. At a position minimizing the
number of minimal supports, every offer on such a support has an
immediate return through the incoming vertex.

[Which colour pairs must the cut carry?](PALETTE_CUT.md) gives a
common proof of the return bound and the connectivity step in Brooks'
theorem. Delete the replacement and try to align the colours left
for it on the two shores. Every available pair costs a crossing edge.

[Which exits can a replacement use?](BLANK_PALETTE.md) applies
the same principle before moving. At a largest partial colouring,
every spare for a blank high with an offer needs two exits whose
colours agree at just one end. They must still reach that spare
after deleting the fixed components private to all its rivals.

[What can the shuffle change?](SINK_PALETTE.md) separates the blanks
and gives a single Hall obstruction throughout the sink. At a blank
with an offer the same shortage of colours survives every walk as
long as the fixed vertices keep their colours.

[Recolouring the fixed components](FIXED_REPAIR.md) separates the
private parts of the competing witnesses. At most one stationary
member of the offered row touches private parts for two candidates.
A single-edge test for Kempe switches applies even after erasing
all shared releases.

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

## When only two edges remain

There is a useful fact about any 5-critical graph $K$. Suppose
$K-w$ has a two-edge cut between $S$ and $B$, and $d_K(w)\le5$.
Then **$w$ has degree five, and neither end of either edge is
adjacent to $w$**. In particular, deleting a low leaves a
3-edge-connected graph.

Indeed $w$ has at least two neighbors on each shore. Say it has
exactly two on $B$. The cut between $S+w$ and $B$ has size four.
By the [four-cut lemma](../bk9-core/Proof/FourCut.lean), in every
4-coloring of one shore the four ends have the same color, and on
the other shore they have four different colors. The repeated end
$w$ tells us which is which. The two exit edges therefore start at
vertices of the same color as $w$ and finish at vertices distinct
from both neighbors of $w$ in $B$. This proves nonadjacency.

If $w$ had just two neighbors in $S$ as well, the other four-cut
would force the starts of the two exits to have **different** colors
in every 4-coloring of $S$. Restrict a coloring of $S+w$ to $S$.
This is impossible. See [TwoExits](TwoExits.lean).

At first return, if $w$ is absent we need four exits. If there
are exactly two, the degree bound on the host inside $V(K)$ means
that $w$ uses all its host edges there. Both old ends therefore
miss $w$ in the host, and by the reverse trial they miss $x$ too.
In particular neither belongs to the departing release group.
[Walk.remote](Walk.lean) says that either there are at least three
possible sources or at least two sources outside both neighborhoods.

## Where the exits lead

**Every exit leads to an old neighbor outside $W$.** Start just
after the departure. Until first return each move has a witness
disjoint from $A$. Its departing high cannot see a release $v$ left
in $A$, since all its side neighbors belong to its witness. Its
replacement cannot see $v$ either, since the two see the same
releases. Thus the entire side neighborhood of $v$ stays unchanged.

Suppose $v$ sees an old high $y$ and exits to $z$. If $z$ released
originally, $y,v,z$ would be in the same release group. Then $y$
would see $z$ and put it in $W$. So $z$ is fixed, and stays fixed
in the sink. If both exits ended at $z$, deleting $w,z$ would
disconnect the returning witness. Indeed $z$ needs another neighbor
outside $S+w$ by minimum degree. But a fixed vertex of a witness
is low, and a separating pair in a 5-critical graph of maximum
degree five consists of two highs. This proves the following
restriction from [ExitStar](ExitStar.lean).

**If two exits share a target, neither source sees any old high.**
Here and above “two exits” means exactly two edges between $S$ and
$B$.

There is a second restriction. If the target $z$ is high in $K$,
it releases now and so it released originally. Every old release
neighbor $y$ of $v$ in $W$ was in the group of $z$. Hence $y$ sees
$z$. It cannot have been high, so in particular $y\ne x$. Thus
$y$ stayed here, and $z$ being high puts $yz$ in $K$. **A high
target takes the entire old release group of its source in $W$.**

In particular, with two distinct targets, a source leading to a
high target had no release neighbor in $W$. For a common target,
the separating pair forces that target high. The sources then see
each other and no other old release in $W$. Each has three fixed
neighbors in $J$, since its exterior contact leaves room for only
four neighbors in $W$.

These are separate lemmas about an actual walk. The unconditional
proof still uses only the lower bound on the number of sources.

### Two distinct fixed targets

Suppose the only exits are $uz$ and $vt$, with distinct fixed
targets $z,t\in B$. Here is what [the first-return argument](ExitReduction.lean)
gives without critical density.

* Either $B$ is a four-clique of fixed vertices, $w$ sees two of
  them, and **the same witness already existed immediately after
  the departure**,
* or there is a **strictly smaller counterexample to Conjecture 12.1**
  with a low vertex whose four neighbors are all low.

To see this, first take a stationary release $y$ next to $x$.
It stays next to $w$. If a neighbor of $w$ in $B$ released, it
would see $y$ by transitivity on releases. The unchanged star of
$y$ puts that neighbor in the original part. Fixed sets are constant
in the sink, so it released there too. It would then see $x$ and
belong to $W-x$, a contradiction. Thus every vertex of $B$ that
meets the other side of the cut is fixed, hence low in $K$ and of
degree at most three in $K[B]$.

**Four colors.** In every 4-coloring of $B$, four particular vertices
use all four colors. If $w$ has two neighbors in $B$, take those two
and both targets by the four-cut lemma. Otherwise take the three
neighbors and **either** target. Indeed any missing color on the
three neighbors can be given to $w$, and the four-cut on the other
side forces $w,z,t$ to agree. See [FixedBoundary](FixedBoundary.lean).

**Add one vertex.** Join a new vertex to these four and take a
5-critical subgraph. It contains the new vertex since $B$ alone is
4-colorable. The vertex and its four neighbors have degree four.
Any high keeps all five original edges, so the highs still form
disjoint cliques. The single-contact condition at a high four-clique
also survives. In the original witness the four highs and their
common opposite face form an eight-clique, and the new vertex sees
only lows. See [ForcedCore](ForcedCore.lean).

In an Ore graph of maximum degree five larger than $K_5$ every low
sees a high. Here is a direct proof. Each tip of the last join
retains at least three edges from the edge child, so each can take
at most two edges from the split vertex. They must take two each,
and both tips become high. Every previous high survives. Now use
induction in each child, observing that in a five-clique every other
vertex saw the affected vertex or vertices. This [argument](OreContact.lean)
needs no restriction on high adjacency.

Thus the new critical graph is non-Ore unless it is $K_5$. In that
case the four vertices form a clique and have no further neighbors
in $B$. Anything left over would have at most two edges out in $K$.
So $B$ is exactly that clique, and the case with three neighbors
is impossible since the unused target would lie outside the clique.
All four vertices are fixed throughout. The whole witness therefore
fits in the part just after $x$ was replaced by $w$.
See [BoundaryReduction](BoundaryReduction.lean).

**Using both targets.** When $w$ sees three vertices in $B$,
there are disjoint regions around $z$ and $t$, with no edge between
them. Neither region meets the three neighbors. Each has at least
three distinct high neighbors in the common remainder, each sending
just one edge into that region.

Indeed, keep both critical subgraphs, one for each target. The one
for $z$ omits $t$, which has at most three available edges. Every
edge inside $B$ must have both ends together in at least one of the
two supports. Otherwise color $K$ after deleting this edge. Both
subgraphs still force $w=z=t$ in color, impossible since the four
ends in $S$ have four different colors. This proves separation of
the two omitted sets. A vertex omitted by both would have no edge
in $B$ and no external contact either.

Cut off the set omitted by the subgraph for $z$. Only $vt$ goes
out to $S+w$, so three more edges must go to the common part.
Their ends there already use four places in the subgraph. A terminal
cannot spare an edge, since it needs all three of its neighbors in
$B$. Any other end must therefore be high and can pay for just one
edge. Interchange the targets for the other region. The two sets of
high neighbors may overlap. See [TwinCores](TwinCores.lean).

**What remains open.** The smaller graph uses an artificial vertex.
It need not be a witness in any partition, so one cannot iterate
first return on it. The [monochromatic side](THREE_ENDS.md) now gives a
smaller counterexample even for the immediate four-clique. The [dependency audit](CompareAudit.lean) checks the
two reductions and the non-Ore conclusion separately from the book
theorem, which still uses density.

### Why the two cuts alone cannot finish the proof

Here is an example with two non-Ore critical witnesses. It obeys
the local capacity and reverse trial tests. It fails the release
condition just proved. It is not a partition counterexample.

Start with the complement of the blow-up of a pentagon with parts
$\{0\},\{1,2\},\{3,4\},\{5,6\},\{7,8\}$ in this cyclic order.
Delete the edge $03$. Add a triangle on $10,11,12$, joining $0$
to $10$ and $3$ to $11,12$. Complete this common graph twice.
Each time add a five minus an edge $pq$, join $p$ to $0,10$ and
$q$ to $11,12$. Use $13,\ldots,17$ with $(p,q)=(13,14)$ for $J$
and $18,\ldots,22$ with $(p,q)=(18,19)$ for $K$. Take their union
and add the edge $13\,18$.

Each witness has 17 vertices and 38 edges, so its potential is
one. The [exhaustive check](check_two_exits.py) tests failure of
4-colorability and every single vertex and edge deletion. Put
$x=13$, $w=18$ and take the high $0$ as the stationary mate.
The reverse trials from $w$ and $0$ both pass. The only two
vertices needing slack are $11,12$. Their exits both end at $19$.
Both see the old high $3$, while $19$ is high in $K$. This is
precisely what the fixed-target argument excludes.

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

[Two lows and a bridge](BALANCE.md#two-lows-and-a-bridge) removes
the earlier use in the choice of the initial partition. By
[decomposing at separating pairs](BALANCE.md), the fork and count
need the bound on lows only for 3-connected graphs satisfying the
two high-vertex conditions of Conjecture 12.1.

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
The trial test, persistence and the [entire Ore argument](PEEL.md)
are independent of critical density.

With exactly two exits and a non-Ore returning witness, both a
common target and two distinct targets now yield a counterexample
to Conjecture 12.1 at least four vertices smaller. Minimality of
the partition does not rule out that graph. A local exclusion of
exactly two would still leave returns with three or more exits.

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
