# Rows at a sink

[Classification](SinkRows.lean) · [Qualification](Qualification.lean) ·
[Board moves](BoardMoves.lean) · [Full rows](FullRows.lean)

Start with an edge of a witness whose ends are high.
Here a high survives if it is not an endpoint of any original
detachable four. Take the whole row of releases consisting of one
end and its release neighbours on the side $X$. Write $p$ for its
size. [Selected.group_cases](SinkRows.lean) proves that the row lies
in the witness and gives one of two conclusions.

* A **reserved pair** has a six-clique as opposite carrier. One end
  has an opposite twin and sees a fixed low triangle outside that
  carrier. The triangle lies in the witness.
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
members are high. No vertex of $A-x$ releases, since
it would be another row member. Saturation puts the triangle in the
witness and fixedness forces all its internal edges. Neither high needs
to move to certify this triangle.

## Two qualifying neighbours

Write $D$ for the opposite carrier, $s=|D|$. A high $x$ sees
at least $10-s$ vertices outside $D$ on its own side, all in the
witness. If any chosen replacement sees such a contact, every member
here sees it by the trial test. All such contacts share a universal
triangle in $D$. Use three members here when possible, and for a pair
use its one chosen replacement as third vertex. Thus at most $8-s$
of the contacts can be seen by any chosen replacement.

[Ready.qualifies](Qualification.lean) gives two fixed neighbors
missed by all the chosen replacements. At most $p$ members and
replacements combined see each. Conversely, if a replacement sees
a contact outside $D$ satisfying this bound, some member here misses
it. The trial test excludes the contact from every witness here.

## Keeping a whole row

At a sink a recorded $D$ has four occupants opposite and a constant
set of fixed occupants here. All remaining occupants here form the
release group. Its size is therefore constant. A domain updated by
[turn](BoardMoves.lean) or left unchanged by moves of disjoint groups
still has the right number of members, so [Ready.full_row](FullRows.lean)
recovers the entire group. Distinct ready carriers have disjoint
domains. A ready row cannot be reserved.

[Local choices](SIMULTANEOUS.md) use these facts for one step at
a time. Only the prescribed vertices and contacts are remembered.
