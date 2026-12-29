# Rotate the differences, then translate the colours

[More singles than triples](SINGLETONS.md) · [The colouring theorem](PaletteBalance.lean) · [The previous Hall test](HALL_CORE.md) · [Where BK still uses density](BALANCE.md)

In the cut problem, the lows have degree four and the highs degree
five. High components are cliques. Write down the high neighbours of
each low in a row.

A low edge illustrates the difficulty with reserving two contacts.
Suppose the rows are $abc$ and $def$. We might have one reservation
at each end. That does not give us two vertices in either row to
colour alike. What does failure tell us about **all six** entries?

If we cannot extend over the edge, the two rows show the same three
distinct colours. So every colour occurs evenly often. This gives
one condition on the six entries. In particular, putting the four
colours at the points of $\mathbb F_2^2$, their sum must vanish.

Here is a case where that condition pays for the whole colouring.
Suppose each low component is an edge or a triangle and its six
contacts are distinct, two in each of three high cliques. Allow any
mixture of the two types of components. **The graph is four-colourable**
provided the highs are four-colourable. This works with cliques of
different sizes, including fours, with no connectivity hypothesis.

## Why the same rule works on both sides of the mixture

Call the sum of the colours of two members of a high clique their
*difference*. It is one of the three nonzero vectors.

* For a blocked low edge the three differences sum to zero. They are
  therefore all different.
* For a blocked low triangle every row shows the same pair of distinct
  colours. Each high pair sees exactly that palette, so the differences
  are all equal.

Fix two differences. In either case at most one choice of the third
still permits a blockage. For the triangle we can even discard one
high pair and ask just whether the other two differences are equal.

More generally make a request on a nonempty set $U$ of highs consisting
of one pair in each of some high cliques. We want **some colour to
occur oddly often** in $U$. Choose one such request per low component,
so that every member touches the component and a successful request
guarantees extension.

**Rotate.** Start with any proper colouring of the high cliques
minimising the number of requests with zero sum. Call these requests
active. Fix a clique $Q$. Cyclically permute its three nonzero colours,
leaving zero fixed. This is a linear map, so the difference on every
pair in $Q$ takes three distinct values over the three rotations.

A clique of order $r$ sends at most $r(6-r)\le9$ edges outside itself.
Every request using it costs at least two of those edges. Over the
three rotations, each of at most four requests can be active at most
once. At a minimum, **at most one active request uses $Q$**.

**Translate.** For each active request, put zero on one vertex of one
of its pairs. Translate each of its other cliques so the selected pair
avoids zero. These choices are compatible since active requests share
no clique. Translations leave every pair difference unchanged, so the
inactive requests still have nonzero sum. The active ones now contain
zero exactly once. This proves the claim.

The [rotation lemma](RotatePairs.lean) actually allows five requests
per part. [PairContact](PairContact.lean) proves the four-request bound
for graphs and extends over the lows.

## A bit left in every clique

Each high clique can still translate by some nonzero $d_Q$. If it
belongs to an active request, take the difference of that request's
pair in $Q$. This just interchanges the two colours of the pair.
Otherwise take any nonzero vector. All these translations can be
chosen independently.

Now allow further requests $R_j$ on **arbitrary** sets of highs. Again,
we want some colour to occur oddly often in each set. Form the binary
matrix
$$
M_{jQ} = |R_j\cap Q| \pmod 2.
$$

**Theorem.** If the rows of $M$ are linearly independent over
$\mathbb F_2$, we can meet all the further requests while keeping every
paired request. The available directions $d_Q$ may be different in
every clique.

Here is the point of the independence condition. The possible changes
in the vector of colour sums form the binary space
$$
W=\left\{\left(\sum_Q M_{jQ}x_Q d_Q\right)_j:
             x_Q\in\mathbb F_2\right\}.
$$
Write $\rho$ for the rotation above. Each $d_Q,\rho d_Q$ is a basis of
the colour plane. Since $M$ has full row rank, $W+\rho W$ is the whole
space. Apply the following lemma with the present sums as forbidden
values. [Lean](SpareBit.lean)

**Two-bit lemma.** If $W+\rho W$ is the whole space, one vector of
$W$ avoids a prescribed value in every coordinate.

**Proof.** In one coordinate project either its first or its second
bit onto the first axis. We can choose which bit so that the new
space $W'$ still has $W'+\rho W'$ equal to the whole space.

Indeed, take $x,y\in W$ with $x+\rho y$ supported on that coordinate
and nonzero there. Retain a bit which is nonzero in at least one of
$x,y$ there. The projected combination is still supported there and
nonzero, since the first axis and its rotation are independent.
Its rotation is also available, since $\rho^2=1+\rho$. We can therefore
correct that coordinate arbitrarily while leaving all others alone.

Repeat, projecting the forbidden values along with the coordinates.
At the end $W'$ lies on the first axis in every coordinate. It must
contain every vector on those axes, as only the zero vector lies on
both the first axis and its rotation. Choose the complementary bits
and lift. $\square$

[Lean proof](TwoDirections.lean)

## Where the rows come from

There is no need for the entire low component $D$ to be two-connected.
Take a two-connected set $B\subseteq D$, allowing a single edge.
Use rows at vertices in $B$ with no low neighbour outside $B$.

Suppose extension over $D$ fails. Greedily colour $D-B$ towards $B$.
The remaining lists in $B$ have size at least the internal degrees.
They must all be equal, by the degree-list lemma. At the selected
vertices these lists have lost no further colours. Hence the selected
rows have identical palettes and no repetitions. A repetition would
give list surplus and allow us to colour the component towards it.

Two ways to obtain requests follow.

1. Take the symmetric difference of two selected rows. Cancelling the
   common entries leaves every colour with even multiplicity in a
   blockage. If the difference is nonempty and meets each high clique
   in zero or two vertices, use it as a paired request.
2. If one selected row has size at most two, take four distinct
   contacts anywhere in the selected rows, two in each of two high
   cliques. In a blockage each pair must show the entire common
   two-colour palette. This again gives a paired request.

Use these rules wherever possible. For each remaining component take
any symmetric difference as in (1) and use it as $R_j$. A low edge
whose ends see two different whole high triangles, for example, gives
a row of $M$ with two ones. If all remaining requests are of this form,
a forest on the high triangles suffices.

[Rows and cancellation](PairRows.lean) · [Mixed theorem](PaletteBalance.lean)

## What a critical obstruction must do

With at least one low, the highs alone are four-colourable by
criticality. Hence for **every simultaneous choice** in the remaining
components there must be a nonempty subfamily whose requests meet each
high clique an even number of times in total. Otherwise the matrix has
full row rank and the theorem gives a four-colouring. The
[binary dependence](ParityCircuit.lean) is obtained by a linear
functional annihilating the column space.

This is a necessary condition. An even family alone need not prevent
colouring. Even a cycle of whole-triangle requests gives a dependence,
although the triangles can simply omit different colours at consecutive
vertices of the cycle. At the other extreme, identical rows give the
empty difference. Some low components, including trees with only one
usable row in each end block, may yield only that trivial test.

The audited implication [book_of_dependence](PaletteBalance.lean) reduces
BK to the [two excess bounds](CUTS.md) on graphs resisting these choices.
Those bounds are still open without critical density. The unconditional
proof continues to use it.
