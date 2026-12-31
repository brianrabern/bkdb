# What can we erase before choosing the replacement?

[The shuffle](SHUFFLE.md) · [The original shortage](SINK_PALETTE.md) · [One changed edge](EdgeRepair.lean) · [Shared releases](SharedRepair.lean) · [Audit](CompareAudit.lean)

Suppose we leave a vertex blank. The [same shortage of colours](SINK_PALETTE.md)
can follow us all round the shuffle if we leave the fixed vertices
coloured as they were. How much of that colouring can we throw away?

**There is a common graph on which we can start with any four-colouring.**
With the seat still empty it extends over the private parts of all
the chosen witnesses at once. Even the releases shared by two of
those parts can be left to the end.

Now try an occupant. It has at most three neighbours in the common
graph, so give it any available colour. If putting the erased vertices
back fails, we can locate a union of components that every Kempe
switch on either of two prescribed colour pairs misses or touches at
least twice. The union has to reach a private fixed neighbour of
the occupant.

## One changed edge

Here is the general colouring argument. On $E$ we have a proper
$k$-colouring from prescribed lists. We want to add a disjoint set
$D$ whose vertices have degree at most $k$ in $E\cup D$, with all
$k$ colours allowed on $D$. A *switch* on $B\subseteq E$ is possible
if, from **every** allowed colouring of $E$, we can change the colour
of every vertex of $B$ and no other vertex of $E$, staying proper
and within the lists.

**Lemma.** Suppose every nonempty union of components of $D$ has
exactly one edge to some possible switch. Then we can colour
$E\cup D$ respecting the lists on $E$.

**Proof.** Otherwise take a smallest $A\subseteq D$ for which this
fails. For each $z\in A$ colour $E\cup(A-z)$. All $k$ colours must
appear at $z$, so all of its neighbours are present and their
colours are distinct. In particular $A$ is a union of components
and each member has degree exactly $k$ in $E\cup D$.

Take a switch with just one edge $uz$ into $A$, with $u\in E$.
Use the colouring just obtained for this $z$. Make the switch and
give $z$ the old colour of $u$. $\square$

This is [stalled](EdgeRepair.lean). In particular, to use a given
four-colouring, partition its colours into two pairs. Allow each
exterior vertex the two colours in its pair. Each component of
either bichromatic graph is a possible switch since its vertex set
is unchanged by any of the allowed recolourings.
[Pairing.repair](PairRepair.lean)

## A common graph for all the candidates

Work at a [maximum partial colouring](BLANK_PALETTE.md) on $Y$ in a
sink. Suppose the blank $x$ has an [offer](PrivateSides.lean).
The candidates are $x$ and the whole spare pool of that offer.
There are at least three. Write $s_i$ for the position obtained by
putting $i$ in the seat, with $s_x$ the original position. For each
$i$, the graph on $Y+i$ needs five colours by maximality. Take **any**
critical witness on $T_i\subseteq Y+i$. It contains $i$.

The fixed set $F$ is common to all positions. Call a component of
$G[F]$ full at $s_i$ when it has no [hole](SINK_INVARIANT.md) there.
Any component meeting a witness there is full.

Keep in $E$ the releases in $Y$ and the vertices in $Y$ of fixed
components full at two or more candidate positions. Set
$$
D_i=T_i\setminus(E+i).
$$
The following facts explain this choice.

1. **Each candidate has at most three neighbours in $E$.**
   The original high loses two specified fixed contacts whichever
   spare we use. They are holes at every other candidate position.
   Each spare has at least two fixed contacts outside the original
   witness. They miss $x$ and every other spare, by saturation and
   [separation](RIVAL_CUTS.md). So they too are holes at all the
   other positions. Every candidate uses two of its five places
   outside $E$. [Offer.three](CommonOutside.lean)
2. **Different $D_i$ lie in disjoint families of fixed components.**
   A fixed component meeting two such tests would be full twice
   and hence retained. In particular there are no edges between
   different tests. [Test.separate](PrivateRepair.lean)
3. **Every vertex in $D_i$ has degree four in $E+i+D_i$.**
   It has precisely its four witness neighbours on $T_i$. A further
   neighbour in $E$ would have to release, since membership of a
   fixed vertex in $E$ is decided on its whole component within $Y$.
   But a release adjacent to a fixed witness vertex is in the
   witness. [Test.degree](PrivateRepair.lean)
4. **Every component of $D_i$ touches $i$.** It lies in a fixed
   component full at $s_i$ with a hole at another candidate position.
   A hole there is adjacent to $i$, by comparing the two degrees.
   Follow a fixed path to this contact. Leaving $T_i$ from a fixed
   witness vertex puts us in a pendant piece attached only at that
   vertex. A path to $i\in T_i$ must return to the same vertex.
   Thus we can stay inside $D_i$ until reaching a neighbour of $i$.
   [Test.contact](PrivateContact.lean)

With the seat empty every component of every $D_i$ therefore has
a vertex of degree at most three. Colour greedily towards it. This
works simultaneously over any colouring of $E$.
[Offer.restore_tests](JointRepair.lean)

## Where can two tests interfere?

A vertex $u\in E$ seeing $D_i$ releases and belongs to $T_i$. It
has at most one spare edge since it needs four neighbours in $T_i$.
If it also sees $D_j$, that edge is spent. Interchange $i,j$.
Thus **a shared release serves just two candidates and has one
edge to each private part**. [Test.one_other](JointRepair.lean)

In fact any witness on $Y+k$ containing $u$ has $k\in\{i,j\}$.
Otherwise both private neighbours would be missing. In the test
for $i$, every neighbour of $u$ in $E$ is compulsory. Consequently
two shared releases adjacent or joined through fixed vertices of
$E$ have the same pair. Indeed the first witness follows the edge,
or the fixed path by [fixed contact](SpareBarrier.lean), and takes
the second release too. Do this in both directions.
[Between.same_pair](SharedPairs.lean)

**At most one stationary member of the offered row is shared.**
Two such members are adjacent, hence have the same pair. Choose a
third candidate. It sees both, and its witness misses both. That
leaves three places for four neighbours. [shared_row](SharedRow.lean)

## Erase the shared releases too

Let $S$ be any set of shared releases, possibly all of them. Put
$E_0=E\setminus S$. Each shared release has degree at most three
even in $E+i$, since its two private neighbours are outside.
Adding $D_i$ brings this to at most four. With the seat empty,
colour $S$ greedily and then restore all the tests as before.
[restore_shared](SharedRepair.lean)

Now colour $E_0+i$ arbitrarily, pair the colours, and apply the
lemma to $S\cup D_i$. The full graph under test contains $T_i$,
so some nonempty union $A$ of components has no switch meeting it
in one edge. It must contain part of $D_i$, since otherwise every
member would have degree at most three in $E_0+i+A$. Thus $A$
contains a component of $D_i$ and in particular a private fixed
contact of $i$. This works for every pairing. The set $A$ may
depend on the pairing and the colouring. [Test.with_shared](SharedRepair.lean)

## The remaining gap

The simultaneous extension concerns the chosen witness pieces
with the seat empty. It does not assert that every colouring of
$E_0$ extends to all of $Y$. To contradict maximality by this route
it would suffice to find one candidate and a paired colouring that
gives a single hit on every possible obstructing union in its test.
That would colour a graph containing an actual critical witness.
We have no proof that such a choice exists, or that a maximum
partial colouring must supply an offer at a blank. The book proof
still uses critical density.
