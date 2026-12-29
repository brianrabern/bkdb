# A five-clique cannot come back

[Colour the return](OPEN_FIVES.md) · [Two places per vertex](TwoSlots.lean) · [The exchange](ChaseFive.lean) · [Application to the lows](SwingRows.lean)

Suppose a colouring has to distinguish the two rows $xu$ and $yv$,
where all four entries are different vertices. We could require $x$
to differ from both $y$ and $v$. Or we could require $y$ to differ
from both $x$ and $u$. Draw the comparisons as arrows. The alternatives
are

$$
y\longrightarrow x\longrightarrow v
\qquad\text{and}\qquad
x\longrightarrow y\longrightarrow u.
$$

Either way we use one outgoing place at $x$ and one at $y$. Can we
pick the directions independently? Almost. Brooks' theorem leaves
just one obstruction. The freedom to reverse the middle edge gets
rid of it.

## A colouring lemma

Start with a graph of maximum degree three. At each vertex allow two
outgoing arrows. Pay for every old edge with one arrow, at either end.
Use the remaining places in pairs at distinct vertices $x,y$, each
with the choice of paths above. Leave unused places empty.

**Lemma.** We can choose a path for each pair so the resulting graph,
ignoring directions and repetitions, is four-colourable.

**Proof.** Any induced subgraph on $n$ vertices has at most $2n$
edges. Hence a 5-critical subgraph would be 4-regular and so, by
Brooks, a five-clique.

Every five-clique uses all ten of its places internally, once per
edge. Two consequences will do most of the work.

1. Two different fives are disjoint.
2. A set with at most one outgoing arrow cannot split a five.

Indeed, if $k$ vertices of a five lie in the set, they send at least
$2k-\binom{k}{2}$ arrows out. For $1\le k\le4$ this is at least two.
This proves (2) and gives (1) by taking a five as the set.

Minimise the number of fives. Suppose one remains, say $W$. Since
every vertex has at most three old neighbours, each vertex of $W$
lies on some new edge in $W$. So even if we are forbidden to change
**one** prescribed path, we can change another. Just take a vertex
outside the three vertices of the prescribed path and use a new edge
at that vertex.

Say the path is $y\to x\to v$. Whether our new edge is the first
or the second, $x$ is in $W$, since no arrow leaves $W$. Change to
$x\to y\to u$. This removes $xv$, which had only one arrow. It leaves
at most one arrow out of $W$, whether $y$ is inside or outside.
Thus no new five meets $W$.

There must be a new five. Since it misses $x$, it must contain $y$.
There is at most one such five. The number of fives is therefore
unchanged, and $x\to y$ is the only arrow leaving $W$.

Repeat at the new five, forbidding the path just used. Here is why
the process cannot turn back. The union $A$ of the fives left behind
has just one arrow out, entering the current five. The new path we
change has neither tail in $A$, since an arrow from $A$ to the current
five would be that forbidden arrow. Thus the arrows from $A$ stay
put. No new five can meet $A$, by (2), since any five wholly inside
$A$ was already there. Adjoin the current five to $A$. Again there
is just one arrow out, leading to the next five.

This strictly enlarges $A$ at every step. $\square$

[Lean proof of the path choice](SwingPairs.lean)

## Where do the places come from?

Take a graph of maximum degree five. Let $L$ consist of degree-four
vertices and put $H=V\setminus L$. Call these the lows and highs.
For a low vertex its row consists of its neighbours in $H$.

In each component $D$ of the lows take a two-connected set $B$
and select $m$ vertices in $B$ with no low neighbours outside $B$.
Suppose their rows are disjoint pairs. Different components may use
the same highs.

**Theorem.** The graph is four-colourable under either assumption.

| Maximum degree in the high graph | Rows needed per component |
| --- | --- |
| at most two | three |
| at most three | four |

In particular the first line allows an arbitrary mixture of high
isolates, edges and triangles. The second allows high four-cliques.
The highs need not form cliques at all.

**Proof.** If a colouring of the highs fails to extend to $D$, colour
$D-B$ greedily towards $B$. The lists left on $B$ have size at least
the internal degrees. By the [common list lemma](PairRows.lean)
all those lists must agree. The selected vertices have lost no
colours to $D-B$, so their rows all have the same palette.
It suffices to distinguish any two selected rows in each component.

Give each high two places. Every old high edge asks for one place
at either end. Each selected row asks for one place at either entry,
but each component can discard $m-2$ rows.

For Hall's condition pay half at each end of an old edge. Pay $1/m$
at each entry of a row and $1-2/m$ into its component's discard bin.
Each bin receives exactly $m-2$. A high with $d$ high neighbours
receives at most

$$
\frac d2+\frac{5-d}{m}\le 2
$$

in both lines of the table. This fractional assignment implies Hall's
condition on the individual places, so there is an integral assignment.
Keep two rows per component with real places. Their entries are disjoint,
so we have the choice of paths at the start of the proof. The lemma
gives a colouring distinguishing the two rows in every component.
It extends to the lows. $\square$

[Hall calculation](SwingHall.lean) · [Colouring and critical consequences](SwingRows.lean)

## Relation to the shuffle

The [earlier argument](TWO_TAILS.md) gave each high one extra arrow.
It allows repeated contacts on low cycles when all highs form triangles.
Here the old edges enter the reservation problem too. This lets us
use both places at an isolated high, for example. More importantly,
the return argument works for any collection of the indicated paths
once we have the places.

The [two-cut argument in the shuffle](SHUFFLE.md) counts two edges
needed at first return. Here the obstructions are fives and the same
count works with directed edges. One outgoing arrow is harmless.
We only need to protect the last path used.

The hypotheses on rows are real restrictions. A low edge has rows
of size three, and even a low triangle can have repeated contacts.
The proof does not yet give the [two excess bounds](CUTS.md), and
the unconditional proof of BK still uses critical density.
