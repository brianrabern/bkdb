# What a failed reservation tells us

[Rotate the differences](ROTATE_PAIRS.md) · [Two tails for a low edge](LOW_EDGE_ARROWS.md) · [The cut problem](CUTS.md) · [Dependency audit](CompareAudit.lean)

Take the graph of the cut problem. The lows have degree four and the
highs degree five. Here we assume the highs induce disjoint cliques of
order at most three. Write the high neighbours of each low in a row.

A repeated colour in one row settles its whole low component. The low
has more available colours than low neighbours, so we can colour towards
it along a spanning tree. We try to choose an independent subset of one
row per component and reserve two entries in each, all distinct. The
[pairing lemma](ArrowPairs.lean) lets us make each pair monochromatic.

How much does a failure of Hall tell us? There are two answers.

* With at least three entries per chosen row, **one missing reservation
  is harmless**. The proof takes one exchange.
* [Even arbitrarily large shortages](#a-family-with-no-small-cut) can
  coexist with all the cut hypotheses and arbitrarily large excess of
  lows. Those graphs are colourable. In fact the same three highs can
  settle a low edge and two low triangles, by using an equality and an
  inequality together.

## One free colour class

**Lemma.** Partition the highs into independent sets, all but one of
size at most two. There is a proper four-colouring of the highs constant
on each set. Different sets may receive the same colour.

**Proof.** Identify each set. If the quotient needs at least five colours, take
a 5-critical subgraph. Each ordinary vertex has degree at most four,
hence exactly four. It represents a pair and all four original incidences
lead to different neighbours in the critical graph.

Remove the exceptional vertex if present. The remaining graph is connected
by 2-connectivity, has minimum degree at least three, and is a Gallai
forest since all its vertices had degree four in the critical graph.
Take an end block, possibly the whole graph. A non-cut vertex has at
least three neighbours in the block, so the block is a clique of order
at least four.

Take four vertices of this clique. Above each are two original vertices.
Their three incidences with the other pairs split $2+1$. Thus among the
eight original vertices exactly four have two neighbours among the eight.
But such vertices come in whole triangles. $\square$

[Lean proof](FreeClass.lean)

## Moving the vacancy

Let $R_i$ be the chosen sets, all independent and of size at least three.
Write $N(A)=\bigcup_{i\in A}R_i$.

**Theorem.** If $|N(A)|\ge 2|A|-1$ for every $A$, the graph is
four-colourable.

**Proof.** Give each row two slots and allow one dummy entry everywhere.
Hall fills all slots. Discard the dummy. At worst one row $D$ holds
just one entry $u$.

Try another entry $x$ of $D$. If free, take it. If some row $J$ holds
$x,y$, put $u,x,y$ in the free class. This settles both rows unless
$u$ sees $y$.

Suppose every repair fails. Try two distinct alternatives $x,z$ in
$D$. Their owners hold
$$
J:\quad x,y \qquad K:\quad z,w .
$$
The owners differ since $u$ sees neither $x$ nor $z$, but sees both
partners. So $u,y,w$ form a whole high triangle.

Give $x$ to $D$. Now $J$ has just $y$. Try a third entry of $J$,
different from $x,y$. Its partner must see $y$. That partner cannot
be $u$, whose mate is $x$. It must be $w$, so the third entry is $z$.
Symmetrically $x$ belongs to $K$.

Thus **all three rows contain $x,z$**. Give these two highs the same
colour and keep every other reservation outside the three rows.
$\square$

[Exchange](Borrow.lean) · [Colouring and critical consequence](RowReserve.lean)

## Where to look when the shortage is larger

Maximise $\delta(A)=2|A|-|N(A)|$, taking a smallest maximiser $A$.
Each member has at most one private entry in $A$, by removing it.
For every family $B$, applying maximality to $A\cup B$ gives
$$
|N(B)\setminus N(A)|\ge 2|B\setminus A|.
$$
So all outside components can reserve their pairs wholly outside
$N(A)$. They can keep them while we change every choice inside.

In a critical graph this gives three tests.

1. No independent subset of $N(A)$ meets some row of every component
   in $A$ twice. The row can be at **any** low of the component.
2. Choose independent sets inside $N(A)$ as requests. Each component in
   $A$ must have a row containing some request. The same request may
   serve many components. Some subfamily of requests must fail Hall
   for two slots each.
3. If each request has at least three entries, some subfamily must be
   short by **at least two**, even if the outside rows have size two.

Indeed, combine the outside pairs with the free class in (1), the Hall
pairs in (2), or the preceding exchange in (3). In (3) restrict the
free class to $N(A)$ before adjoining the outside pairs.

[Lean on maximum deficit](HallCore.lean) · [Shared requests](SharedRows.lean)

## A family with no small cut

Here is why a shortage alone cannot give the [desired bounds](CUTS.md)
by cut counting. We give a family with no separating pair and with
$e(A,B)+|X|\ge5$ whenever $X$ consists of lows and neither shore is a
clique of lows. All rows are independent. No two rows share a pair.
The graphs are **not critical**.

**One column.** Take five highs $a,b,c,d,e$. Add two low triangles
and a low vertex $t$. The table gives their rows.

| Low vertices | High neighbours |
| --- | --- |
| First triangle | $ad,bd,cd$ |
| Second triangle | $ae,be,ce$ |
| $t$ | $abc$ |

Each high now sees three lows. We shall give it two high neighbours
and pair the vertices $t$ into low edges.

**Joining columns.** Start with a simple 3-edge-connected cubic
bipartite graph with even $k$ vertices on each side, for instance the
prism over an even cycle of length $k\ge4$. Call the two sides black
and white. At each vertex put three columns, one for each incident edge.
Join the three $a$'s in a triangle, and likewise the $b$'s and the $c$'s.

* For each base edge form a triangle from $d,e$ of its black column
  and $d$ of its white column.
* At each white vertex form a triangle from its three $e$'s.
* Pair the $t$'s arbitrarily within each side of the bipartition.

This uses every high once in a high triangle. We have $6k$ columns,
$30k$ highs and $42k$ lows. The excess is $12k$. Even the strict
inequality $e(P,Q)<|P|+2|Q|$ holds for all sets of lows $P$ and highs
$Q$ with nonempty union. The left side is at most three times the
smaller size. Equality would require equal sizes and only $t$'s in
$P$, whereas each high sees at most one $t$.

**Cuts.** Splitting the five highs in a column costs at least three
using only its low contacts. If $a,b,c$ split, each of $d,e$ pays for
a crossing or a deleted low on a two-edge path to the other side.
The star at $t$ costs one more. If $a,b,c$ stay together, an opposite
hub pays for three such paths.

Each split high triangle separately costs two. At cost at most four,
a split column would therefore be unique and every high triangle would
stay intact. The other columns are connected through their triangles
even with this column omitted. Indeed, the remaining columns at each
base vertex are joined via the $a$-triangle and at most one base edge
is lost. Every high in the omitted column is in a triangle touching
another column. So the split is impossible.

With no split column, splitting a base vertex costs six from the
$a,b,c$ triangles. Splitting the base graph costs at least six from
three base edges. Thus all highs are together. A shore of lows that is
not a clique meets at least two low components and pays at least four
edges to highs. Equality at cost four would leave exactly two lows,
both in triangles, with no deletion and no further crossing. Impossible.

**Deleting two vertices.** Within each column the contact graph contains
a subdivision of $K_{3,3}$ with sides $a,b,c$ and $d,e,t$. Only the
edges to $d,e$ are subdivided, once each. The surviving branch vertices
remain connected after two deletions. This follows from 3-connectivity
and 3-edge-connectivity of $K_{3,3}$, and after deleting one branch
vertex the remaining $K_{2,3}$ has no bridge. At every base vertex at
least one of the three triangles on corresponding letters survives
intact. At most two base edges lose a triangle. Thus all surviving highs
are connected. A stranded subdividing vertex whose two ends were deleted
can reach a high through a triangle mate.

## How badly do reservations fail?

Choose any row at each low component. Each low edge chooses one column.
In each chosen column we now have three requests on five highs.
Taking these columns together gives deficit at least $3k$. More
generally, $m$ rows each contained in one of $n$ sets of size at most
$2r+1$ have maximum deficit at least $m-rn$. Assign the rows to their
sets and keep the groups with more than $r$ rows. A group of size
$s>r$ contributes at least $2s-(2r+1)\ge s-r$.
[Lean count](Columns.lean)

Even disjoint pairs **and one free class** cannot secure a repeated
colour per component in the sense of the cover in [Borrow](Borrow.lean).
For each black low edge take a column where its row is secured. Three
distinct pairs on five highs cannot be disjoint, so at least two pairs
lie in the free class. This requires at least three highs of the column
in that class. Since $d,e$ are adjacent, at least two of $a,b,c$ are
needed. At each black base vertex the class can take only three of
these nine letters across its three columns. It can support at most
one chosen column there. But $3k/2$ black edges need support at just
$k$ black base vertices.

## One equality and one inequality

On every column impose the same condition.
$$
\operatorname{col}(a)=\operatorname{col}(b)\ne\operatorname{col}(c).
$$
The equality settles the row at $t$. The inequality settles **both**
triangles. For example the rows $ad,cd$ either have different palettes
or one has a repeat. A blocked triangle requires identical lists of
size two throughout.

**General rule.** Identify any matching of nonadjacent highs. Each
unmatched high may ask to differ from one high that makes no request,
including either member of a pair. All requests can be met at once.

Indeed, point each arrow at the target class. The [only possible
obstruction](LOW_EDGE_ARROWS.md) requires four singleton classes sending
arrows in a directed cycle. Here every arrow stops at its first target.
[Lean proof and extension over the lows](Patterns.lean)

The construction and its cut analysis above are hand proofs. The
[finite check](../../research/check_hall_columns.py) builds the prism,
checks degrees, contacts, a colouring and every two-vertex deletion,
and certifies the mixed cuts separating highs by five paths from a
fixed high to each other high. The Lean proofs cover the general
count and colouring rules, not the construction.

**What remains.** A critical graph must defeat the combined rule as
well as the Hall tests. We do not yet know how to force a suitable
system of equalities and inequalities or a small cut from a violation
of the excess bounds. The unconditional BK proof still uses density.
