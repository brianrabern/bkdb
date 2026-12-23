# Rows at a sink

[Classification](SinkRows.lean) · [Qualification](Qualification.lean) ·
[Board moves](BoardMoves.lean) · [Full rows](FullRows.lean)

Start with an edge of a witness whose ends are surviving highs.
Here a high survives if it is not an endpoint of any original
detachable four. Take the whole row of releases consisting of one
end and its release neighbours on the side $X$. Write $p$ for its
size. [Selected.group_cases](SinkRows.lean) proves that the row lies
in the witness and gives one of two conclusions.

* A **reserved pair** has a six-clique as opposite carrier. One end
  has an opposite twin and sees a fixed low triangle outside that
  carrier. The triangle lies in the witness and avoids every
  original detachable interior.
* A **ready row** has $p-1$ distinct spares and a persistent domain.
  Every surviving high in the row can use any spare. Each departure
  at a sink gives the return walk with the usual slack condition.

The classification itself holds at every current position. The sink
hypothesis gives the return walk and constancy of the fixed set.

## Why a nonclear member decides the case

Let $Q$ be the common opposite four. Every release sees its entire
opposite carrier apart from itself. For a nonclear release $x$ use
a recorded own four $A$ through it and a completion $w$ of $A$.
Then $w$ lies in $Q$. A missed completion of $Q$ outside $A$ would
give the forbidden second five. Thus we can start from any row member,
including one that was not originally chosen as a high.

If $x$ lies in a seven-clique, the two fives $A+w$ and $Q+x$
extend to sevens confined to $A\cup Q$. Every relevant five through
$x$ or $w$ stays there. In particular every completion of $Q$ on
$X$ is in $A$, and $A$ is the only extendible own four through $x$.
This last fact lets us drop the bare-edge hypothesis in the
[exchange](CrossSwap.lean). Confinement also supplies exactly the
property of a clear release needed in the [tree proof](PairedMoves.lean).

Both carriers are recorded. A swap preserves the four occupants
**in number** on each recorded side, so its two vertices have identical
memberships in all records. Having opposing records puts them under
the ordinary tag rule. Comparing each row member with one common
partner gives a single tag for the row and all the completions of
$A$. Same-tag vertices on $X$ must complete $Q$. There are at least
as many completions of $A$ as of $Q$ by [paired_count](CrossCount.lean).
The balanced holds inequality for this one tag gives $p-1$ unheld
partners in [Selected.paired](PairedRow.lean). At later positions we
read the same two records again, so the trials persist.

Otherwise take a second row member $y$. If $y$ belonged to $A$, the
five $A+w$ and the opposite six would fit in eight places and the
policy would omit the five. Hence $y$ is outside $A$. The
[double-completion lemmas](Reserved.lean) give twins $x,w$ and
identify the entire opposite carrier as $Q+x+y$. Thus $p=2$ and both
members are surviving highs. No vertex of $A-x$ releases, since
it would be another row member. Saturation puts the triangle in the
witness and fixedness forces all its internal edges. A detachable
interior needs sixteen incidences, at most twelve internal and exactly
four across its cut. Its vertices are low, and only its two endpoints
can be adjacent from outside. Hence [a surviving high](Interior.lean)
keeps its entire neighbourhood when those interiors are removed.

## Two qualifying neighbours

Write $D$ for the opposite carrier, $s=|D|$, and $U$ for the domain
of $2p-1$ vertices. Every domain member sees all other vertices in
$D$. We have $p+4\le s\le8$. Call an outside vertex bad if it sees
more than $p$ domain members.

**Two bad vertices have at least three common contacts in $U$.**
Indeed $2(p+1)-(2p-1)=3$. These three vertices see everything else
in $D$ and both bad vertices. The eight-vertex bound for a universal
triangle gives $s+2\le8$. For $p\ge3$ this is impossible. Even
one bad vertex requires $s+1\le8$. For $p=2$ every bad vertex
sees the same domain triangle, so the bound applies to all of them
at once. In every case at most $8-s$ outside vertices are bad.

A release has five side neighbours, at most $s-5$ in $D$ since
$Q+x$ already takes five places. Thus at least
$(10-s)-(8-s)=2$ outside neighbours qualify. Both are fixed by
separation. If a spare sees such a vertex, some row member misses
it. Trying that member against the spare excludes the vertex from
every witness at the position.

## Keeping a whole row

At a sink a recorded $D$ has four occupants opposite and a constant
set of fixed occupants here. All remaining occupants here form the
release group. Its size is therefore constant. A domain updated by
[turn](BoardMoves.lean) or left unchanged by moves of disjoint groups
still has the right number of members, so [Ready.full](FullRows.lean)
recovers the entire group. Distinct ready carriers have disjoint
domains. A ready row cannot be reserved.

## Remaining work

These are local results for the shorter proof. An actual board must
still put the rows and indexed spare places together simultaneously
and prove closure for its chosen fixed vertices. The fixed set here
contains every nonrelease on the side. The low-vertex lemma guarantees
all edges **within the witness**, without asserting that every fixed
side neighbour belongs to that witness. The Ore alternative and the
criticality and counting arguments for the suppressed graph also
remain to be constructed. [from_boards](Motion.lean) is conditional.
