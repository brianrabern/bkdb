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
disjoint triangles and each triangle has six distinct high neighbours,
then $G$ is four-colourable.

Different triangles may use the same six highs. In fact, in each low
component it suffices to find a two-connected set of lows with three
vertices having no low neighbours outside the set and having two
high neighbours each, all six distinct. This is
[`six_contacts`](SixContacts.lean).

## Why count modulo three?

Colour the highs. Each vertex of a low triangle has at least two
colours left. The only way to get stuck is to leave the same two
colours at all three vertices. So each of the two forbidden colours
occurs **three times** among the six contacts. The
[common list lemma](ContactMix.lean) gives the same conclusion for
the three chosen vertices in the general statement.

Forget which contacts were paired. It will suffice to prove this.

> Given disjoint cliques of orders at most four and an indexed family
> of six-element sets, suppose that a vertex of a clique of order $r$
> belongs to at most $6-r$ sets. There is a proper four-colouring in
> which every set has a colour whose multiplicity is not divisible
> by three.

Indeed each high in the graph has at most $5-(r-1)$ low neighbours.
Call a six-set satisfying the conclusion *safe*. Write each colour as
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

Ask each six-set and each high triangle to take both bit values. In
each high four, pair the vertices arbitrarily and ask each pair to
split. Each request offers all pairs in its set, with inequality
prescribed. We make no request for a high edge.

To check the lemma give each vertex six units. In each part reserve
six units, then pay six per trapped request. A part with no trapped
six-set pays easily since the high requests are disjoint and have at
least two vertices each.

Otherwise charge one at each member of each trapped six-set and
reserve one more at each member of any one such set in the part.
Nobody pays more than six. Each vertex of a high triangle still has
at least $6-3-1=2$ units and each vertex of a high four at least
$6-2-1=3$. This pays every trapped high request.
[The count](BitAccount.lean) · [The first split](FirstSplit.lean)

Among all assignments splitting the six-sets and leaving at most two
of each bit in each high clique, minimize the number of three-three
splits. Call those sets *balanced*. If a vertex can switch its bit
within its clique and belongs to any sets, they cannot all be
balanced. Switching would improve every one of them. Consequently

* every vertex belongs to at most four balanced sets (only an
  isolated high could belong to five), and
* a member of a same-bit pair in a high triangle or four belongs to
  at most two (in a triangle it can switch, in a four its total
  is at most two).

[Switching one bit](MiddleSplit.lean)

## The high edges

A high edge with both ends alike is the exception. An end might
belong to three balanced sets. **Save the switch for later.**

As long as an unmarked such edge has an end meeting at least three
balanced sets untouched by previous marks, mark that end and set
the edge aside. Ignore all sets containing marks for the second bit.

## The second bit

Split each remaining same-bit pair in a high clique. For each
remaining balanced set ask to split at least one of its two triples,
offering all pairs within either triple. Omit the request if it
already contains a pair we must split.

Again charge one per vertex of each trapped six-set. This time the
two triples may be in different parts. In each part meeting a trapped
six-set we have a whole triple, so reserve **two** on each of its
three vertices. Unpaired vertices pay at most $4+2$. Each required
pair belongs to at most two remaining balanced sets per end, and
at most one end lies in the reserved triple. This leaves at least
$12-4-2=6$ units for the pair. Parts meeting no trapped six-set are
as easy as before. The lemma supplies the second bit.
[Lean proof](SecondSplit.lean)

Now switch the first bits of the marks **in the order they were
made**. At each switch the other end of its edge keeps the old bit,
so either second bit is available. The three balanced sets that
justified the mark still have their original first bits. All three
become safe, splitting two against four. At most one other set
contains the mark. Choose the second bit to make that set safe too.
This is possible since changing the last colour changes one of the
multiplicities by one. Each switch therefore leaves every set it
touches safe, even if some were touched before. $\square$

[Divisibility](Thirds.lean) · [Ordered repair](MarkedEdges.lean)

## What remains

In a [critical core](CUTS.md) with at least three highs and only
triangles as low components, we now need **both** a high four and a
high meeting a low triangle at least twice. The first follows from
[the fork argument](FORK_ROWS.md), the second from this theorem.
They need not be witnessed by the same vertices in the argument.
See [`repeated_triangle`](SixContacts.lean).

[Colour one high last](ONE_VETO.md) shows that a high can have exactly
two contacts in at most one low triangle and describes the forced
colours there. Repeating a contact changes the count. A trapped triple might only
have two distinct vertices on which to reserve six units. Also, the
argument chooses one six-set per component. It gives no bound on the
number of other lows if some components supply no such set. The
general [excess bound](BALANCE.md) remains open by this route.
