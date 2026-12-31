# What one piece can force

[The shuffle](SHUFFLE_TALK.md) · [The common triple](OutsideColours.lean) · [The paths](SinkLinks.lean) · [The count](LinkBudget.lean) · [Brooks and cuts](#brooks-and-cuts)

[Four neighbours together or one common pair](COMMON_PAIR.md) strengthens the common triple below. All the splits for a fixed connected erasure separate the same pair of components.

Colour as many vertices as possible on one side, allowing the position
to vary within a sink. Keep the coloured set $Y$ and its four-colouring.
Call $x$ a **candidate** if some reachable position has $Y$ and $x$
on that side, with $x\notin Y$. This includes the original blank and
any replacement we can bring in while keeping $Y$. We cannot colour
$Y+x$, even if we start afresh.

Here is a way to compare different candidates. Erase a nonempty
connected set $D\subseteq Y$ whose vertices all have degree at most
four in $G[Y]$. Consider only candidates with no neighbour in $D$.

**Common triple.** Suppose that $Y-D$ splits into two shores with
no edge between them, and that $x$ has at most three neighbours on
the first and at most two on the second. Then it has three neighbours
on the first, in three distinct colours. **The missing colour is the
same for all such candidates and all such splits.**

For example, if two of these triples have two vertices in common, the
other two vertices have the same colour in *every* four-colouring of
$Y$. If they are adjacent, the two triples are impossible. The omitted
colour itself may vary with the colouring.

## Why do the colours occur together?

Use the [one-colour lemma](BoundaryCertificate.lean). For a connected
piece that could be coloured before erasure, there is a colour $m$
such that keeping its exterior colour class unchanged suffices to put
the piece back. This is the substantive list-colouring input.

Suppose no component of $Y-D$ contains neighbours of $x$ in all
three colours other than $m$. Choose red among those three. In each
component interchange red with a colour other than $m$ missing from
the neighbours there. Red may already be missing. The components can
be treated independently. Put $D$ back and give $x$ red. This
contradicts maximality. So **one component supplies all three
colours**. It has to lie on the shore with room for three. $\square$

The same proof handles any erased set $D$ with the same degree bound. Set aside one certificate
colour per component of $D$. For every candidate missing $D$, a single
component of $Y-D$ supplies all colours not set aside. The certificates
are chosen before the candidate, the supplying component afterwards.
Repeated certificates cost only once. See
[together_outside and triple](OutsideColours.lean).

The argument works in any coloured graph with a family of individually
blocked additions. The role of the sink is to give us that whole
family over one set $Y$.

## If the exterior is connected

Ordinary connectivity can hide a shortage of paths in two colours.
Fix red and blue. On $Y-D$ keep the red–blue edges. Every erased
component whose certificate is outside the pair can be ignored.
For each other component add at most **one** link between two red or
blue vertices on its boundary. The ends may have the same colour.

The [binary extension lemma](BoundaryBinary.lean) lets us choose the
ends so that switching together at them suffices to restore the
component. An end outside the two colours has no effect, so in that
case the link can be dropped. These are sufficient conditions for
extension. A link need not be an edge of the original graph.

**The same graph serves all the candidates.** For each, it contains
a path from some red neighbour to some blue neighbour. Otherwise
switch the union of the components meeting its red neighbours. This
preserves every link, restores every erased piece and frees red.
The links are chosen before we know which candidate or cut we will
test. See [EraseLink](EraseLink.lean), [CommonLinks](CommonLinks.lean)
and [SinkLinks](SinkLinks.lean).

Consequently, if a cut separates all the red neighbours from all the
blue ones and no red–blue edge crosses it, some erased component must
touch both shores in these colours and have a red or blue certificate.
For just one erased component, demands for red–blue and red–green
force its certificate to be red, even on different cuts or for
different candidates. See [LinkCover](LinkCover.lean).

### How many independent demands?

Suppose each candidate has just one neighbour of each of the two colours.
Contract the ordinary red–blue components. Join the two components
required by each candidate. Take a forest of these required joins.
Do the same for green–yellow. Then

$$
 |F_{\rm rb}|+|F_{\rm gy}|\ \le\ \text{number of erased components}.
$$

Indeed, each forest must become connected within each of its trees
using the added links. Each link reduces the number of components by
at most one. The two pairs draw on disjoint supplies, since each
erased component has just one certificate colour. Ten requests for
the same join can still cost just one link.

[LinkBudget](LinkBudget.lean) proves a version allowing repeated
neighbour colours. Give each ordinary component a switch bit.
Suppose we have $2^r$ assignments such that the difference of any two
separates *all* the red neighbours from *all* the blue neighbours of
some candidate. Record one bit per eligible piece, whether its link
ends agree. Equal records would make the difference constant on every
augmented component, contradicting the path just proved. Thus at least
$r$ pieces certify red or blue. Add the other pair's bound. In the
forest example assign the differences on its edges freely and
propagate from a root of each tree.

**What remains.** The cut through a connected piece is an assumption.
An arbitrary first return can have direct edges across the cut, or a
replacement can touch the erased set. And a large family of candidates
can all ask for the same connection. We still need a reason, from the
legal departures, that these connections cannot all be shared.
This argument has not replaced the density theorem in the BK proof.

## Brooks and cuts

There is a short way to see the analogous obstruction with $k$
colours. It only uses swaps and greedy colouring.

**Brooks, in the critical case.** Let $G$ be vertex-minimal with no
$k$-colouring, $k\ge3$, and maximum degree at most $k$. If $G$ is
incomplete, take an induced path $xvy$ (criticality gives connectivity).
If deleting $x,y$ separates two nonempty shores, colour each shore
together with $x,y$ separately. Ignore the colours on $x,y$.
For each of these two vertices we want its two sets of missing
colours to overlap. Each set is nonempty and the two sizes sum to
at least $k$. Rename the colours on one shore to satisfy the first
request. If the other fails, its two lists partition the palette,
so at least $k-1$ transpositions repair it. At most one spoils the
first request. Thus we can put both vertices back, a contradiction.

So $G-x-y$ is connected. Give $x,y$ the same colour, then colour
the remaining vertices in decreasing distance from $v$ in $G-x-y$.
Each vertex except $v$ has a neighbour still to come, and $v$ sees
a repeated colour. This proves Brooks. $\square$

### The general exchange calculation

A request asks for $f(P)\cap Q\ne\varnothing$, where $f$ renames one
palette and $P,Q$ are nonempty. Write $p=|P|$, $q=|Q|$ and charge
$\max(0,k+1-p-q)$. A satisfied request can veto at most that many
transpositions. To spoil it we must swap its sole common colour with
a colour outside both sets.

Take a minimal unsatisfiable family. Omit one request and satisfy the
rest. All $pq$ swaps between its now disjoint sets repair it. Each
must be vetoed. Including the omitted request, the total charge is
at least

$$
 pq + k + 1 - p - q = k+(p-1)(q-1).
$$

Thus total charge below $k$ always works. At equality a positive-cost
request with $p,q\ge2$ can be inserted last. Lean uses this insertion
form in [RepairCount](RepairCount.lean) and [AlignCut](AlignCut.lean).

### A low vertex costs one, even next to other lows

In a graph vertex-minimal with no $k$-colouring ($k\ge2$), split the
vertices into nonempty shores $A,B$ and a set $X$ of degree-$k$
vertices. Then

$$
 e(A,B)+|X|\ge k.
$$

At equality the vertices of $X$ can be distributed back to obtain an
ordinary $k$-edge cut extending these shores.

**Proof.** Suppose the cost is at most $k$. Move any vertex of $X$
seeing at most one neighbour on one shore to the opposite shore.
Cost never increases. If $X$ empties, each crossing edge gives a
request of cost one (its left colour must land among all colours
except its right colour). Criticality forces at least $k$ edges.

Otherwise colour the shores independently. Pick a root $v$ in each
remaining component $C$ of $X$. It sees at least two neighbours on
each shore. Ask for a repetition among the exterior colours it sees.
If there is one already on a shore, we need no request. Otherwise
the sets of **used** colours give a request of cost
$1+d_C(v)\le |C|$, with at least two choices on each side. Along
with the crossing edges we can meet all these requests, even at
equality. Colour each component towards its root as in Brooks.
This contradicts criticality. $\square$

This generalises the [four-colour permutation count](CUTS.md).
[AgreeCut](AgreeCut.lean) and [MixedAlignment](MixedAlignment.lean)
give the proof. [AlignmentBrooks](AlignmentBrooks.lean) derives
Brooks via the mixed cut and also gives the first-return bound.
Place the replacement on the shore that costs fewer crossing edges.
For $k=4$ it contributes at most two since its degree is at most
five. We still need two units elsewhere, even if we count each
deleted low as one unit. The [two-cut proof](SHUFFLE_TALK.md)
is shorter for that special case.
