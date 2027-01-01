# Which witnesses can coexist?

[The shuffle](SHUFFLE_TALK.md) · [Simultaneous avoidance](SmallPosition.lean) · [The colouring lemma](ShoreTouch.lean) · [The bound for a row](DisagreementFamily.lean)

Suppose a critical witness has only three ways out. Can another
witness overlap it? At the same position the answer is immediate.
Cut the second witness where it leaves the first. It needs four
edges. Each starts at a release of the first witness, since a fixed
vertex keeps every witness neighbour still present. So the second
witness cannot leave.

What happens when there are four or five ways out? Apply the
argument in both directions. This gives a rule for the entire
family at one position. We then ask what survives when we change
positions.

See [What survives a change of position?](TRANSPORT.md) for the
answer in terms of the holes of a single reference position.

## Eight exits disappear on taking a union

Work on side $X$ in a sink of the selected shuffle in a minimum BK
counterexample. A support is **minimal** if it induces a graph that
cannot be four-coloured but every proper subset can. An exit of a
support $T$ is an edge of $G[X]$ from a release in $T$ to $X-T$.
Call a minimal support **small** if it has at most three exits.
There is no restriction on its order.

Write $e(A)$ for the number of exits. Let $A,B$ be two critical
witness supports at this position. Suppose they meet and neither
contains the other. Then

$$
                e(A\cup B)+8\ \le\ e(A)+e(B).
$$

Indeed, cut the witness on $B$ at $A\cap B$. As above, at least
four exits of $A$ end inside $B$. Interchange $A,B$. The eight
edges counted in this way disappear on taking the union. Every
exit of the union was an exit of at least one of the two sets.

The same argument works for unions connected by overlapping
witnesses. For each cut, use any one witness that crosses it.
In particular, starting with one minimal support and adding others
that meet and enlarge the union, we get by induction

$$
      \sum_{j=1}^m (8-e(A_j))\ \le\ 8-e\left(\bigcup_j A_j\right).
$$

Minimality ensures a new support cannot contain the previous
union. If each support has at most seven exits such a sequence
has length at most eight. If each has at most five, the length
is at most two. There may be many more supports inside
the union.

**Closure.** If $e(A)+e(B)\le11$, then every witness meeting
$A\cup B$ lies entirely in it, regardless of its own exit count.
Indeed the union has at most three exits.

**Consequently, in a connected family of distinct minimal supports
with at most five exits each, any two determine the same union.**
Start with an intersecting pair. A third support meeting either
lies in their union. It must meet both since it cannot be contained
in either. Apply closure to each new pair. Now repeat along any
chain of intersections. Equivalently, each vertex of the union is
missing from at most one member of the family.

See [merge, closed_pair and same_union](WitnessUnion.lean).
The condition on the sum matters. At twelve the union itself
can still have four exits by this count.

## One position for all the rows

Use an [offer](RIVAL_CUTS.md) in the precise sense of the shuffle.
A critical witness on $W$ has two highs in a ready row of size
$p\ge3$. One of them, $x$, is eligible to leave. Any of the $p-1$
spares across the partition may replace it.

**Theorem.** There is a single position in the sink at which the
following hold for every such offer.

* $W$ misses every small support. No fixed vertex of a small
  support is adjacent to $x$.
* All but at most one choice of spare leave the entire family of
  small supports unchanged.

**Proof.** Choose a position with as few small supports as possible.
As long as a support is present, its exit count is constant. Indeed,
its fixed vertices are unchanged and every release has five side
neighbours, of which a prescribed number lie in the support.

At most one spare can introduce a small support. Otherwise take
two such supports. Each contains its spare. Each meets $W-x$,
since the spare sees at least two vertices there and needs four
neighbours in its witness out of five available. Apply the
[replay theorem](REPLAY.md) to these two immediate returns, with
both walks empty. One support contains a critical witness with at
least four exits. By minimality that witness occupies the whole
support, a contradiction.

We have at least two choices. Any choice introducing no small
support must preserve all of them by minimality of the count.
Consequently $x$ belongs to none. If $W$ met a small support, the
opening cut argument would put all of $W$, including $x$, inside
it. And any fixed vertex of a small support keeps every adjacent
release, so it cannot see $x$ either. $\square$

See [unique_introduction](AvoidSmall.lean) and
[simultaneous_avoidance](SmallPosition.lean). The argument allows
$W$ to be nonminimal. In particular, if $W$ is minimal and has
an offer at this position, it has at least four exits.

## Two savings must touch

Here is a separate colouring argument. It works for every palette
size and needs no shuffle.

Suppose $H-x$ has a $k$-colouring $c$ but $H$ does not. For
$A\subseteq V(H-x)$ write $d_A=|N_H(x)\cap A|$ and let $r_A$
count the edges leaving $A$ in $H-x$. Call a colour locked on $A$
if it appears on a neighbour of $x$ in $A$ in every colouring of
$H-x$ agreeing with $c$ outside $A$. Let $\ell_A$ count these colours.

**Lemma.** If $d_H(x)\le k+1$, any two sets satisfying
$r_A<d_A(k-d_A)$ intersect or have an edge between them.

**Proof.** Swap a locked colour with a colour missing on the
neighbours of $x$ in $A$, just inside $A$. The swap must spoil a
boundary edge. That edge identifies both colours, since just one
is locked. Hence

$$
                   \ell_A(k-d_A)\le r_A.
$$

Thus each set in the lemma saves at least one, in the sense that
$\ell_A\le d_A-1$. If two such sets $A,B$ are disjoint and have
no edge between them, we can recolour them independently. Every
colour must be locked on one of them or appear at a neighbour of
$x$ outside both. Otherwise free that colour on each and give it
to $x$. This gives $k\le d_H(x)-2$, a contradiction. $\square$

Lean proves the [product bound](ShoreColours.lean) and the
[independent recolourings argument](ShoreTouch.lean) separately.

**Corollary.** In a 5-critical graph, deleting a vertex of degree
at most five leaves at most one two-edge cut, up to exchanging
shores.

Every nontrivial cut of the deletion has size at least two by
counting the cuts in the original graph with $x$ on either side.
Each of two disjoint nonempty shores of boundary two has two or
three neighbours of $x$ by four-edge-connectivity. So the lemma
forces an edge between them. If any vertices remain, they have at
most $2+2-2=2$ edges to the shores and at most one to $x$,
impossible. Thus disjoint such shores are complementary.
For nested shores apply this to the smaller and the complement
of the larger. For incomparable shores use their two differences.
The sum of the two boundaries cannot increase on taking differences,
so each difference has boundary two. See [unique_two_cut](OneThinCut.lean).

## When two old exits have to serve everybody

Return to the shuffle. Here we want each swap to produce a return,
so we may choose a position minimizing the number of **all** minimal
supports, with $W$ minimal. This is a different minimum from the
first theorem. More generally, we need only assume
the indicated returns exist.

Suppose $W$ has at most two exits. For each of $q$ distinct offered
spares choose a critical witness containing it immediately after
the swap. The rows may differ. Let $p$ be a lower bound on their
sizes. As in [Put any return last](UNSEEN.md), let $D_j$ consist
of the exterior releases in return $j$ which also occur in some
return $k$ and have an exterior neighbour in $k$ omitted by $j$.

**Theorem.** For any spare $i$,

$$
       \left|\bigcup_{j\ne i}D_j\right|\ \ge\ p(q-1).
$$

For a row of three, each of its two returns supplies at least
three such lows. For a row of four, any two of its three returns
supply at least eight distinct lows between them. Comparing just
two returns and including the two exits back into $W$, each
return has at least $p+2$ exits when the whole row is used.

**Proof.** Draw $W$ and add the returns one at a time, putting $i$
last. In a return $J$ with spare $x$, write $A$ for the vertices
of $J-x$ in $W$, and $B$ for those still undrawn. Both are nonempty
by the [private contact argument](RIVAL_CUTS.md). The cut at $A$
in $J-x$ uses both old exits, since it needs at least two edges
and a fixed vertex cannot supply either. In particular $x$ has
degree five in $J$ by [two-cut rigidity](TwoExits.lean).

After the first return both ends of both old exits are drawn.
So $A$ and $B$ are anticomplete in $J-x$. The spare sees the other
members of its row in $A$ and at least two fixed contacts outside
$W$ in $B$. The latter are absent from every earlier witness while
$x$ is across. Thus $d_A\ge p-1$, $d_B\ge2$ and $d_A+d_B\le5$.
Since $r_A=2<d_A(4-d_A)$, the lemma gives

$$
             r_B\ \ge\ d_B(4-d_B)\ \ge\ d_A+1\ \ge\ p.
$$

Each edge into $B$ starts at an exterior vertex of an earlier
return. It is a release there, missing just that neighbour. Once
the edge is drawn all its side neighbours are drawn, so the
vertex cannot contribute again. This proves the bound. $\square$

See [private_price](DisagreementCut.lean), [row_splits](DisagreementFamily.lean)
and [minimum_exits](DisagreementExits.lean). The last uses the
[two back exits](TightContact.lean) on the old shore, disjoint
from the exterior sources.

## The remaining issue

The two returns after different swaps need not be present together.
[Transporting the union rule](TRANSPORT.md) allows us to compare
them at a cost determined by the holes. The colouring lemma controls
the edges needed to reach fresh vertices, but gives no upper bound
on how many exterior releases can supply them. We also need a reason to find eligible departures without
the density bound. Neither argument removes density from the
[full proof](SHUFFLE.md#where-density-still-enters).
