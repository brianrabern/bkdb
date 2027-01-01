# What can one spare do?

[The common colouring](SINK_COLOURING.md) · [The count](SinkCharge.lean) · [The equality case](SinkLoss.lean) · [Audit](CompareAudit.lean)

If two departures for a spare each lose a blank, **neither can
lose a second**. The same inequality controls the number of
departures that lose blanks and the number lost in each.

## Count the colours at the spare

Work on one side $X$ in a sink of the selected shuffle, under the
minimum counterexample hypothesis. Among all positions choose a
proper four-colouring $c$ with as few blanks as possible, insisting
that all releases are coloured. Let $B$ be the set of blanks.
A witness is a 5-critical subgraph of the side.

Fix a spare $i$ across. For each legal departure $x$ for $i$, let
$Z_x$ be the old blanks that occur in **no** witness on the new
side $X-x+i$. In particular, a blank belongs to $Z_x$ if this
exchange puts a hole anywhere in its fixed component.

**Theorem.** Counting with multiplicity,
$$
\sum_x |Z_x|\le 2.
$$

**Proof.** Suppose some $Z_x$ is nonempty. Let $n_j$ count the
coloured neighbours of $i$ in $X$ of colour $j$.

All four colours occur. Otherwise remove $x$, give $i$ a missing
colour, then restore the blanks in $Z_x$. This last step may require
recolouring. If the enlarged graph were uncolourable, a critical
subgraph would have to contain one of the restored vertices.

Now take **any** departure $y$. Give $i$ the colour of $y$. Who
conflicts with it? Every other release seeing $i$ sees $y$, by the
shuffle trial rule. So the $n_{c(y)}-1$ conflicts are all fixed.
Blank them and restore $Z_y$ as before. Optimality gives
$$
|Z_y|\le n_{c(y)}-1.
$$
The departures form a clique, so we use each colour at most once.
The spare has at most six old neighbours here. Thus
$$
\sum_y |Z_y| \le \sum_{j=1}^4 (n_j-1) \le 6-4.
\qquad\square
$$

[Domains and moves](TreeBarrier.lean) supply the release adjacency
rule. [Drops.pay and FewBlanks.charge](SinkCharge.lean) prove the
argument, even if we only test witnesses avoiding $B\setminus Z_x$.
The sets $Z_x$ in that version must each pass this test as a whole.

There are two ways to attain equality.

* **One each.** Two departures each lose one blank. The two
  departing colours occur twice each and the other colours once.
  After either exchange the unique conflict replaces the lost blank
  in an optimum. It was a hole, since it sees $i$ and misses the
  departure. The two alternatives give different holes.
* **Both together.** One departure loses two blanks. Its colour
  occurs three times and every other colour once. Every other
  departure for this spare keeps all the old blanks visible in
  witnesses. Here the structure extends well beyond the six
  neighbours counted above.

## What happens when both go together?

Write $Z$ for the two lost blanks. Leave $B\setminus Z$ blank
throughout the sink. As in the [trimming lemma](SinkTrim.lean), keep
all releases and just the fixed vertices used in some witness
somewhere, apart from those blanks. Call the retained fixed set
$D$, and write $Y_t=R_t\cup D$ at position $t$.

Two observations matter.

1. At **every** position, deleting one vertex of $D$ cannot suffice
   to colour $Y_t$. It would save a blank. Trimming loses no
   witness that avoids the prescribed deletions.
2. Just after the swap, $Y_t-i$ is colourable. Indeed, any witness
   in it avoids $Z$, so it would fit in the old coloured part.

These are [FewBlanks.stuck and FewBlanks.arrival](SinkLoss.lean).
For the second observation we use the original definition of $Z$.

Leave $i$ blank. Its neighbours must still see all four colours
when any one fixed neighbour is erased. Its release neighbours form
a clique of size at most three. Thus a colour absent from this
clique occurs at least twice on fixed neighbours. With at most five
neighbours altogether there must be three releases and two fixed
neighbours, both of the missing colour $a$.

Give $i$ the colour of any of the three releases and leave that
release blank. The same argument applies, with the same missing
colour. Thus we have a four-clique $Q$ of releases, each with a pair
of fixed neighbours of colour $a$. All eight contacts are distinct
since $Q$ and the common opposite four form an eight-clique, and
an outside vertex sees at most one of its members.

**Erase both contacts of any chosen member of $Q$.** Move the
blank to that member and give it colour $a$. Thus each of the four pairs can take the place of $Z$ in a
global optimum. This is [FewBlanks.loss](SinkLoss.lean).

## Erase the whole four

Put $H=Y_t\setminus Q$. We know one colouring of $H$ in which
all eight contacts agree. What does an arbitrary colouring do?

**In every four-colouring of $H$, the four pairs show exactly the
same set of colours.**

Suppose two pairs differ. The corresponding two releases have
different lists, each of size at least two. Add a third release.
The three lists have union of size at least three, so Hall gives
distinct representatives. This leaves one release blank.
The preceding argument now makes all eight contacts agree, a
contradiction. See [Stuck.palette](SinkRowPalette.lean).

**The eight contacts lie in eight different components of $G[D]$.**

Start again with the colouring in which they all have colour $a$.
Suppose there is a path in $D$ between contacts. Stop at the first
other contact, and erase the path in $H$. Each path vertex has
degree at most four in $Y_t$. Both ends lost a neighbour when
we erased $Q$. Thus the residual lists are at least the internal
degrees, with a spare colour at both ends.

Forbid $a$ at the first end. We still have a spare colour at the
other end, so colour greedily towards it. At most two contacts have
changed and the first has changed. An untouched pair still shows
only $a$, contradicting equality of the four palettes.

The [path argument](SinkContactPath.lean) even permits paths through
other releases of degree at most four in $Y_t$. See
[Stuck.separate](SinkSeparation.lean) and
[PairRow.separated](SinkPairRow.lean).

## What persists?

We can follow **any change of one occupant of this row** between
positions of the sink with the rest of the side unchanged. Move the
blank to the departing release. After the change we have a colouring
with the incoming release blank. The bound of two required fixed
deletions holds throughout the sink. So the argument repeats. The
three common releases keep their two contacts each, forcing the same
colour $a$ on the new pair without changing the colours of $D$.
This also works backwards across the original exchange, regardless
of whether the reverse exchange is itself a legal move. See
[PairRow.replace](SinkPairRow.lean).

In particular, for **any** colouring of the common exterior $H$,
the incoming pair and the outgoing pair show the same palette,
by comparison with a stationary pair. This can be iterated along
a sequence of changes to that row.

[When must every witness keep the four?](KEEP_ROW.md) treats
changes to other rows. The four palettes remain equal whenever
the original occupants are present and the exterior is colourable.
The new argument gives a sufficient condition for the common
colour itself to persist.

The equality cases and the possibility of no lost blank at all
remain open. The [book proof](SHUFFLE.md#where-density-still-enters)
still uses density.
