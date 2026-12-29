# Six contacts, two bits

[The graph theorem](SixContacts.lean) · [The colouring theorem](MarkedEdges.lean) · [The partition lemma](BitForest.lean) · [Audit](CompareAudit.lean)

A triangle of lows has six edges to the highs. The
[Hall count](CYCLE_PACKING.md) credits it with two units for its three
vertices, even when the six ends are distinct. Can we colour all such
triangles at once? The [arrow argument](FORK_ROWS.md) needs an extra
row when there are high four-cliques.

**Theorem.** Let $G$ have maximum degree at most five. Designate some
vertices of degree four as lows. Suppose the remaining vertices, called
highs, induce disjoint cliques of order at most four. If the lows induce
disjoint cycles and no high sees an entire cycle, then $G$ is
four-colourable.

Write the two high neighbours of each low in a row. On each cycle
choose any row $xy$, a row missing $x$ and a row missing $y$. If we
chose the same row twice, fill out to three distinct rows arbitrarily.
These rows have no common entry. Conversely this is impossible if
some high sees the whole cycle.

In fact, in each low component it suffices to find a two-connected set
of lows with three vertices having no low neighbours outside the set,
two high neighbours each and no high neighbour common to all three.
See [`double_contacts` and `rows_or_centre`](SixContacts.lean).
**A name can occur twice in the three rows.** The count that allows
this is the rounding step for the second bit below.

## Why count modulo three?

Colour the highs. Each vertex of a low triangle has at least two
colours left. The only way to get stuck is to leave the same two
colours at all three vertices. So each of the two forbidden colours
occurs **three times** among the six contacts. The
[common list lemma](ContactMix.lean) gives the same conclusion for
the three chosen vertices in the general statement.

Forget which contacts were paired. It will suffice to prove this.

> Given disjoint cliques of orders at most four and an indexed family
> of lists of six vertices, suppose that a vertex of a clique of order
> $r$ occurs at most twice in each list and at most $6-r$ times in all.
> There is a proper four-colouring in which every list has a colour
> whose multiplicity is not divisible by three.

Indeed each high in the graph has at most $5-(r-1)$ low neighbours.
Call a list satisfying the conclusion *safe*. Write each colour as
two bits. If both first bits occur, the only dangerous split is three
against three. Even then it suffices to split either triple on the
second bit. We use the following lemma for both bits.

## A partition version of Hall's condition

Each request offers pairs of vertices, with a prescribed equality or
inequality of bits on each pair. We want to satisfy one offer per
request. A partition *traps* a request if the two ends of each offer
lie in the same part. Different offers may lie in different parts.

**Lemma.** We can meet all requests if, for every partition, the
number trapped is at most $\sum_C (|C|-1)$, summed over its parts.

**Proof.** Induct on the number of requests. If a partition attains
equality and traps a nonempty proper subfamily, solve that subfamily
first. Contract each part. Any partition after contraction lifts to
one before contraction, with exactly the original cost added. The
requests already solved account for that cost, so the remaining
requests satisfy the condition. Solve them by induction, using the
new bit on each part to decide whether to flip all its old bits.
Adjust the prescribed comparisons for the old bits before solving.
This preserves the comparisons already won.

Otherwise, take any request and any offer with distinct ends. Such an
offer exists by the discrete partition. Meet it and contract its ends.
Lifting a partition now costs one. If the lift traps the chosen
request, deleting it pays that one. Otherwise the lift has positive
cost and traps a proper subfamily, so it has at least one unit of
slack. Finish as before. $\square$

[Lean proof](BitForest.lean). The argument is the contraction proof
of the graphic case of the independent transversal theorem.

## The first bit

Ask each list and each high triangle to take both bit values. In
each high four, pair the vertices arbitrarily and ask each pair to
split. Each request offers all pairs of its vertices, with inequality
prescribed. We make no request for a high edge.

To check the lemma give each vertex six units. In a part $C$ pay
six per trapped request, leaving at least six unspent. Charge one
per occurrence in each trapped list. This leaves at least one unit
per vertex. A vertex of a high triangle has at least three left, so
it can pay two towards its triangle. A vertex of a high four has at
least four left, so it can pay three towards its pair. Thus we can
pay for every trapped high request and still have at least one unit
left in $C$. We have spent a multiple of six, so at least six remain.

[The count](BitAccount.lean) · [The first split](FirstSplit.lean)

Among all assignments splitting the lists and leaving at most two
of each bit in each high clique, minimize the number of three-three
splits. Call those lists *balanced*. If a vertex can switch its bit
within its clique and occurs at all, its lists cannot all be balanced.
Switching would improve every one of them, since it moves one or two
entries. Consequently

* every vertex occurs at most four times in balanced lists (only an
  isolated high could occur five times), and
* a member of a same-bit pair in a high triangle or four occurs at
  most twice in balanced lists (in a triangle it can switch, in a
  four its total is at most two).

[Switching one bit](MiddleSplit.lean)

## The high edges

A high edge with both ends alike is the exception. An end might
still occur three times in balanced lists. **Save the switch for later.**

As long as an unmarked such edge has an end occurring at least three
times in balanced lists untouched by previous marks, mark that end
and set the edge aside. Ignore all lists containing marks for the
second bit.

## The second bit

Split each remaining same-bit pair in a high clique. For each
remaining balanced list ask to split at least one of its two triples,
offering all pairs within either triple. Omit the request if it
already contains a pair we must split.

Again charge one per occurrence in each trapped list. This time the
two triples may be in different parts. In each part meeting a trapped
list take a whole triple. Reserve **two units per distinct name** in
it. Unpaired vertices pay at most $4+2$. Each required pair has at
most two remaining balanced occurrences per end, and at most one end
lies in the reserved triple. This leaves at least $12-4-2=6$ units
for the pair.

Here is the point of counting in triples. The reserved triple has at
least two distinct names, so we have saved at least four units. But
every charge in the part comes in threes or sixes. **Saving four
saves six.** A part with no trapped list pays only for disjoint
pairs and has at least six left too. Summing over the parts gives
the lemma's inequality. [Lean proof](SecondSplit.lean)

Now switch the first bits of the marks **in the order they were
made**. At each switch the other end of its edge keeps the old bit,
so either second bit is available. The balanced lists that justified
the mark still have their original first bits. They become safe,
splitting two against four or one against five. At most one other
list contains the mark. Choose the second bit to make that list safe
too. This is possible since changing the last name's colour changes
one of the multiplicities by one or two. Each switch therefore leaves
every list it touches safe, even if some were touched before. $\square$

[Divisibility](Thirds.lean) · [Ordered repair](MarkedEdges.lean)

## What remains

In a [critical core](CUTS.md) whose low components are cycles, some
high must therefore see a whole cycle. **That cycle is a triangle.**
Indeed the lows induce a Gallai forest, so the cycle has odd length.
If its length is five, the high has no other neighbours. Colour the
graph off the cycle and give that high the colour of the other entry
in any one row. The resulting repeat allows extension, a contradiction.
A longer cycle exceeds the degree bound.
See [`full_triangle`](SixContacts.lean).

With at least three highs, [the fork argument](FORK_ROWS.md) also
forces a high four. The common high of the low triangle has at most
two high neighbours, so it lies outside that four.

For rows $xa,xb,xc$ the remaining task is to make $a,b,c$ differ
somewhere or give $x$ their common colour. A trapped triple $xxx$
can reserve only two units. The rounding argument would guarantee
three and we need six. The [one-veto lemma](ONE_VETO.md) also needs
a row missing $x$. The general [excess bound](BALANCE.md) remains
open by this route.
