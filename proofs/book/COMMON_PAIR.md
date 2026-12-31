# Four neighbours together or one common pair

[The shuffle](SHUFFLE_TALK.md) · [The colouring theorem](FourNeighbours.lean) · [The application](ExteriorAlternative.lean)

For the stronger bound using critical witnesses, see [A release can pay only once](EXTERIOR.md).

Several replacements may need a path across the same cut. Counting
paths then tells us very little. Instead, erase one connected piece
and ask which components the paths join. Even if we let each
replacement choose its own cut, **the same two components have to
be on opposite sides of every cut**.

## A colouring lemma

Let $H[S]$ be four-colourable. Erase a nonempty connected set
$D\subseteq S$ whose vertices have degree at most four **in $H[S]$**.
Put $R=S\setminus D$. Consider all vertices $x$ outside $S$ with at
most five neighbours in $S$, none in $D$, for which $H[S+x]$ is
not four-colourable. We test each addition separately.

**Common pair theorem.** Set aside the vertices $x$ with four or
more neighbours in a single component of $H[R]$. If any candidates
remain, there are two distinct components such that **every**
remaining candidate has three neighbours in one and at least one
in the other. The orientation may vary. A fifth neighbour may be
elsewhere.

In particular, suppose we divide $R$ into two shores with no edge
between them and some candidate has at most three neighbours on
each shore. This division separates the common pair. Every remaining
candidate therefore meets both shores, even if we obtained it from
a different division. See [across](PassageCut.lean).

### Proof

Fix a four-colouring of $H[S]$. We use two facts about putting $D$
back, explained in [What one piece can force](AGREEMENT_CUT.md).

1. There is a colour $m$ such that any recolouring of $R$ preserving
   the colour class of $m$ extends over $D$.
2. For each $a\ne m$, take the graph on colours $a,m$ in $R$.
   We can add at most one auxiliary link so that interchanging the
   colours on any union of the resulting components permits us to
   restore $D$. The link is chosen before we specify $x$.

Take a remaining candidate $x$. Some component $A$ supplies neighbours
of $x$ in all three colours other than $m$. Otherwise, choose red
among those three. In each component swap red with one of the three
colours missing from the neighbours there, doing nothing if red is
already missing. Restore $D$ by the first fact and give $x$ red.

So $A$ contains exactly three neighbours of $x$, and at least one
of the at most two neighbours elsewhere has colour $m$. Call a
colour $a\ne m$ eligible for $x$ if it does not occur on those
outside neighbours. At least two of the three colours are eligible.

For each eligible $a$, some $a$-neighbour of $x$ is joined to an
$m$-neighbour in the graph of the second fact. Otherwise swap on
all components meeting the $a$-neighbours and give $x$ colour $a$.
The path starts in $A$ and ends outside $A$. Contract the components
of **all of $H[R]$**. Only the auxiliary link can cross components.
Thus for a given $a$ the same unordered pair serves every candidate
for which $a$ is eligible.

If all outside neighbours always have colour $m$, take any $a\ne m$.
Otherwise choose one candidate seeing a second colour outside its
triple. It has just one $m$-neighbour, so all its eligible colours
give the same pair. Every other candidate shares an eligible colour
with it, since two subsets of size at least two in a three-element
set intersect. This proves the theorem. $\square$

Lean separates the [contraction and intersection arguments](OnePassage.lean)
from the [simultaneous choice of the pair](CommonPassage.lean).

### Why sharing really occurs

Take disjoint four-cliques $abch$ and $pquv$ and add $hu,hv$.
We can colour this graph by giving $h,p$ colour 0 and $a,q$,
$b,u$, $c,v$ colours 1, 2, 3 respectively. In every four-colouring
$h$ agrees with $p$ or $q$. A new vertex $x$ adjacent to $a,b,c,p,q$
cannot be coloured. Erasing $D=\{u,v\}$ leaves a genuine three–two
split.

This is the Ore composition of two copies of $K_5$. Delete $hx$ in
one and split a vertex of the other between $h$ and $x$. We could
give arbitrarily many candidates the neighbourhood of $x$ if we
only tested additions separately. To limit sharing we need something
about the replacements themselves.

## What the shuffle adds

Use an offer in a sink, with old witness on $W$, departing high $h$
and pool $Q$ of at least two spares. Write $F$ for the fixed vertices
of the old side. An old exit goes from a releasing vertex of $W$ to
a vertex of that side outside $W$. Call a neighbour of a spare in
$F\setminus W$ a private contact. The term is justified by
[separation of the fixed components](PrivateSides.lean). No path
of fixed vertices joins private contacts of different spares.

Suppose $h$ is blank in a maximum partial colouring $Y$ over the sink.
For each $i\in Q$ choose a critical witness in $Y+i$. Let $S$ be
the union of their vertex sets after removing the added spares.
Then $S\subseteq Y$ and each addition to $S$ is still blocked.
**Choose $S$ once**, before choosing what to erase.

**Exterior alternative.** For every nonempty connected $D\subseteq S$
of degree at most four at each vertex in $G[S]$, missed by all spares,
one of the following holds.

* An old exit has both ends in $S\setminus D$.
* One component $U$ of $G[S\setminus D]$ misses $W$, contains a
  private contact of every spare, and satisfies
  $$|Q|\le 2|U\setminus F|.$$

Here is the argument. Each spare has five neighbours on its side
after the exchange, including at least two in $W$ and at least two
private contacts. Any four therefore meet both sets. A path from
$W$ to a private contact must use an old exit. Indeed, if it leaves
$W$ through fixed vertices, the first release it reaches must still
belong to $W$ by the [fixed contact lemma](SpareBarrier.lean), and
the fixed component of the private contact misses $W$. See
[path_exit and four_exit](RivalPassage.lean).

Suppose no exit survives. No spare can have four neighbours together.
The common pair therefore contains at least four neighbours of each
spare in its union. One component meets $W$, so it cannot contain
any private contact. The other contains a private contact of every
spare and misses $W$. This is [common_exterior](PoolPassage.lean).
In particular it contains a release, since two spares cannot share a
fixed component. A related [one-sided test](PrivatePassage.lean)
works as soon as one spare is split off on a wholly fixed exterior
shore. Any other blocked spare missing $D$ must have four neighbours
together.

For each release $u$ in $U$, choose an owner $k$ whose witness
contains it. Starting at a private contact of $i$ in $U$, follow a
path in $U$ to the first release. If this release is $u$ and
$i\ne k$, the last fixed vertex before $u$ is absent from the
owner's witness. Indeed, $i$ is still across when $k$ enters, so
its entire private fixed component is absent. Different spares
supply different fixed components. But $u$ has only five neighbours
on the owner's side and needs at least four in the witness.
It can serve **at most one spare besides its owner**. This proves
the bound. See [only_one_other and charge](PassageCost.lean).

## Where this stops

For three spares this argument requires at least two exterior releases.
[Counting across the union of the returns](EXTERIOR.md) raises that to
six and allows us to start at a minimum of the number of minimal
obstructions without a blank. We still need to produce a suitable
erasure and rule out exteriors with enough releases.
