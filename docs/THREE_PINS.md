# How much can two repetitions fix?

**Proposition.** Suppose a least counterexample has three low
components, and two of them offer mixed triples. The third has a
cut vertex. In particular it cannot be a cycle.

The [local lemma](../proofs/bk9-core/AgreementLocalPins.lean),
[bound of four and exclusion of cycles of length at least five](../proofs/bk9-core/AgreementPinCover.lean)
are formalized. The rest is a paper proof. The notation and the
count $\delta+2c\le10$ are from [the previous case](THREE_OFFERS.md).

## The local lemma

Fix colors at a set $P$ of high vertices, called pins. Assume there
is a proper coloring of the highs with these values and every such
coloring blocks a two-connected low component $D$. Call a high a
partial contact if it sees some but not all of $D$.

**Every partial contact is pinned or has at least three pins in
its high clique.** This works with any number of components.

Indeed, suppose $u$ is an unpinned partial contact in a clique $Q$,
with at most two pins there. Take a neighbor $i$ in $D$ and a
nonneighbor $j$ in $D$. In a blocked coloring all vertices of $D$
have identical residual lists and no vertex sees a repeated color
on the highs. These are the degree-list facts used in
[the one-color test](CONJECTURE_12_1.md).

Take any color $k$ different from the color of $u$ and unused on
the pins in $Q$. Interchange it with the color of $u$ in $Q$.
If $k$ was available at $i$, it was also available at $j$. Now $i$
has lost it while $j$ still has it. This is impossible. So $i$
already saw $k$, necessarily in $Q$, since otherwise it now sees a
repetition. Thus every color occurs in $Q$, on a pin or a neighbor
of $i$. As there is at least one such $k$, the vertex $i$ sees two
members of a high four-clique. This proves the lemma.

If the other $r$ components can all be served by repetitions, pin
one witnessing pair for each. There are at most $2r$ pins, at most
$r$ in any one clique. The lemma applies since the other components
remain colorable. In particular for $r=2$ every partial contact is
one of the four or fewer pins. The conclusion holds for **every**
choice of the two repetitions. The [simultaneous theorem](DISTINCT_CLIQUES.md)
guarantees such choices when the two other components offer triples.

## The possible third component

Call the other two components $E,F$. If $D$ offers a mixed triple
we are done by [the three-offer case](THREE_OFFERS.md). In particular
$D$ cannot be a singleton. If it is an edge, both ends must see whole
high triangles, necessarily different since otherwise we get a
five-clique. These six partial contacts violate the bound of four.
(The local lemma works for an edge too, directly by equality of the
two singleton lists.)

Suppose then that $D$ is two-connected. A blocked coloring exists by
criticality. Its lists all coincide and have size equal to internal
degree, so $D$ is regular. Degree four leaves no contact to the
rest of the graph. Write $Z$ for the partial contacts of $D$.

* At degree three every vertex sees one high. There are at least
  three such highs by [three-connectivity](../proofs/bk9-core/AgreementBoundary.lean).
  None is universal by the [three-contact bound](../proofs/bk9-core/AgreementCap.lean),
  since $|D|\ge4$. All must have the same color.
* At degree two we have a cycle. An even cycle can be colored from
  identical lists of size two. On a longer odd cycle each high has
  at most two contacts, since three form a triangle. Counting the
  $2|D|$ contacts gives $|Z|\ge |D|>4$, impossible. This is
  [Least.noLongCycle](../proofs/bk9-core/AgreementPinCover.lean).
* On a triangle with a universal high there are three distinct
  [other neighbors](../proofs/bk9-core/AgreementFan.lean) by
  the lemma Fan.once. All three must have the same color.
* On a triangle without a universal high, each of the two colors
  seen on the highs has at least two representatives. Thus $|Z|=4$.

We are left with two possibilities. Either at least three partial
contacts must all agree, or we have a triangle with exactly four
partial contacts.

## Two triples leave only one pattern

Choose any one mixed triple in each of $E,F$. We can require equality
on any pair in different cliques in each triple, provided the two
equalities are compatible. In particular disjoint pairs can be given
different colors and the injections completed independently. With
such a choice no three pins agree.

If the triples share a pair in different cliques, just pin that
pair. If the triples are disjoint, fix a pair in the first and vary
the pair in the second. We have disjoint pairs, excluding three
agreeing contacts, and two different sets of four pins, excluding
four required contacts.

Suppose the only common position is $u$. If one triple can use a
pair avoiding $u$, fix that pair and vary the other triple as before.
Otherwise the two triples consist of $u$ and a double in a clique.
Their doubled cliques differ, since a common doubled clique would
have four members and violate single contact. We can give $u$ and
one member from each double a common color, varying either choice.
Only $u$ is pinned in every choice.

This leaves exactly two shared positions $a,b$ in a single clique
$Q$, with triples $\{a,b,x\}$ and $\{a,b,y\}$. If $x,y$ are in
different cliques, give them both the color of $a$ or both the color
of $b$. Only $x,y$ are always pinned. Thus $x,y$ lie together in
another clique $Y$. Give them the colors of $a,b$ in either order.
This leaves only the triangle with $Z=\{a,b,x,y\}$.

Each vertex of that triangle sees either $a,b$ or $x,y$. A cross
pair could be made equal by choosing the order. Both kinds occur
since all four are contacts. In particular neither $Q$ nor $Y$ is
a four-clique.

## Counting the last pattern

The choices of triples were arbitrary. Keep the triple of $F$
fixed. Every mixed triple of $E$ must have union $Z$ with it and
share its only double. Thus **every** mixed triple of $E$ is
$\{a,b,x\}$, and similarly every mixed triple of $F$ is
$\{a,b,y\}$. An isolated low offers more than one mixed triple,
so both components have mixed leaves.

Both $Q,Y$ have size two or three. Since $c\ge1$, we have
$\delta\le8$. A pair and a triangle would require one more odd
clique by parity, costing at least ten. There are two cases.

* Two pairs give $\delta=8$, $c=1$. All remaining cliques have
  order four. Both $E,F$ are trees, with no pure leaves since there
  is no high triangle. Their four or more leaves all use $a$, which
  also meets $D$ and has only four low neighbors.
* Two triangles give $\delta=6$, $c\le2$. Again all remaining
  cliques have order four. Each of $a,b$ already spends its three
  contacts on $D$ and one mixed leaf in each of $E,F$. So there
  is exactly one mixed leaf in each, and the other two vertices of
  $D$ both see $x,y$. Each of $x,y$ has also spent all three contacts.
  No pure leaf is possible. But at least one of $E,F$ is a tree.

Both cases are impossible. $\square$

[Reading the two end blocks](THREE_ENDS.md) strengthens this
conclusion to the existence of a leaf seeing a whole high triangle.
That further step is a paper argument.
