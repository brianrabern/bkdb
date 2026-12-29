# Two tails for a low edge

[When Hall fails](HALL_CORE.md) · [The cycle argument](TWO_TAILS.md) · [The colouring lemma](ArrowPairs.lean) · [Low components](LowEdgeArrows.lean) · [The limit of two inequalities](TwoArrowsLimit.lean)

Let the highs induce disjoint cliques of size at most three. The lows have
degree four. Write down the high neighbours of each low vertex in a row.

An isolated edge of the low graph gives us two rows of three. It fails
to extend a four-colouring of the highs precisely when the two rows show
the same three distinct colours. We would like to spend two arrows here,
just as we did for a cycle.

## Why not just aim better?

Take disjoint rows with no other restrictions. Put $1,2,3$ in the first
row and any cyclic shift of $1,2,3$ in the second. An inequality between
two entries excludes at most one of these three alignments. Two fixed
inequalities always leave a bad alignment. [Lean](TwoArrowsLimit.lean)

But there is a cheaper way to spoil a row. **Give two of its entries
the same colour.** How much does that cost?

## A colouring lemma

Start with disjoint cliques of order at most three. Take any matching of
nonadjacent vertices and identify each matched pair. Call the other
vertices singletons. Each singleton may send one arrow to any vertex
of the quotient. Ignore loops, directions and duplicate edges.

**Lemma.** If the result is not four-colourable, it contains a five-clique
made from one pair and four singletons. The six original vertices make up
two entire triangles, and the four singletons send their arrows around a
directed four-cycle.

**Proof.** Take a 5-critical subgraph on $W$. Put $n=|W|$ and let $t$ be
the number of original vertices above $W$. There are $2n-t$ singletons.
The old edges contribute at most $t$, by the old degree bound of two.
Every new edge costs a tail. Thus

$$
2n \le |E| \le t+(2n-t)=2n.
$$

Equality makes the critical subgraph 4-regular, hence a five-clique by
Brooks. Equality in the old edge count says that every original vertex
above $W$ has both old neighbours there. So $3$ divides $t$ and the
preimage is a union of whole triangles.

We have $5\le t\le10$, leaving six or nine. Nine would give a lone
singleton. Its two old neighbours and its own arrow cannot account for
four neighbours. Thus $t=6$. Each of the four singletons needs an
incoming arrow as well as its outgoing arrow. All four arrows must give
different edges. The only possibility is a directed four-cycle.
$\square$

Two consequences are particularly useful.

* With no arrows, any matching of nonadjacent pairs can be given equal
  colours simultaneously.
* We can also allow arrows in pairs from adjacent singletons to a
  common target. If one tail is in the obstruction, so is its mate,
  since the original triangles are whole. Two arrows with the same
  target cannot belong to the required four-cycle.

The matching and the paired arrows can be chosen together, with no
coordination of their targets. [Lean](ArrowPairs.lean)

## The local rule

Reserve two distinct highs $a,b$ in one row of a low edge. Make the
reservations disjoint across components. Write the chosen row as
$a,b,c$.

* If $a,b$ are nonadjacent, identify them. Their row has a repeated
  colour, so its low vertex has at least two colours left.
* If $a,b$ are adjacent, take a high $z$ in the opposite row but outside
  this row. Suppose $z$ is adjacent to $c$, or $c$ also occurs in the
  opposite row. Draw $a\to z$ and $b\to z$. A blockage would require
  the colour of $z$ to occur at $c$. In the first case that violates
  adjacency. In the second it repeats a colour in the opposite row.

For instance, with rows $a,b,c$ and $c,d,e$ we may always reserve
$a,b$ and take $d$ as target if needed. The common contact pays for the
third comparison. With disjoint rows $a,b,c$ and $d,e,f$, an old edge
$cd$ does the same job.

These rules work at every order. A repeated colour gives a surplus at
one vertex of any connected low component, so greedy colouring towards
it finishes the component. The arrow alternative works for a
two-connected component whenever the target is excluded from a row,
since a blocked component has equal residual lists throughout. On a
cycle the row has just two entries, so there is no third comparison.
See [paired and row_hall](LowEdgeArrows.lean).

## The remaining choice

For each component choose one row and a subset of its entries so that
every adjacent pair in the subset has a target as above. If any $k$
subsets together contain at least $2k$ distinct highs, Hall gives the
reservations. For example, a family of admissible triples suffices
when each has one private high and the remaining entries are each used
at most twice. Give the private high weight two and the others one.
Each row gets four and each high contributes at most two.

The [earlier Hall count](TWO_TAILS.md) sees all six contacts of a low
edge. It may assign one tail at each end. It does not give two in a
single admissible row. Nor need a row be admissible. If the two rows
are different whole high triangles, no choice of two entries in one
row permits either move. The two triangles can instead omit different
colours in isolation. Coordinating those omissions with other constraints
is a separate problem.

In Lean, `shortage` gives the necessary failure of Hall for every
admissible row choice in a critical graph. `book_of_shortage` is a
conditional reduction. We still need the [two numerical bounds](CUTS.md)
in the remaining cases. The unconditional BK proof still uses critical
density.
