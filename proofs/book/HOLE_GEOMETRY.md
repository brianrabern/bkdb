# Arranging the holes

[The invariant](SINK_INVARIANT.md) · [The simultaneous theorem](HoleArrangement.lean) · [The abstract principle](TwoRepairs.lean)

Suppose we have already put a hole in each of a number of obstructions.
How do we hit one more without undoing our work?

**If the new obstruction overlaps at most one of the old ones, one
swap suffices, given a local offer.** Try two different replacements
for the same high. Each hits the new obstruction. If both spoil our
work, they revive *different* old obstructions, both of which overlap
the new one.

Here overlap means sharing a fixed vertex. Thus, given the offers,
any family whose overlap graph is a forest can be hit simultaneously.
Remove a leaf, deal with the rest, then put the leaf back. This works
at every order. There is a stronger test for families with cycles below.

## What is assumed

Work on one side of a sink of selected BK moves, under the minimum
counterexample hypothesis. Write $F$ for the fixed vertices. A core
is a minimal subset of $F$ which together with the releases needs
a fifth colour at some position. It is live precisely when it contains
no hole. A hole is a fixed vertex one neighbour short of its maximum
side degree in this sink.

The local hypothesis on a live core $D$ is an [offer](PrivateSides.lean)
on a witness $W$ with $W\cap F=D$. In particular a ready row has at
least three members here, two of them high in the witness, with a
permitted departure $x$ and at least two choices of spare. We only
need the offer if $D$ is still live when we come to add it.

## A hole blocks a component

A fixed component means a component of $G[F]$. If it contains one
hole, no witness meets it. Indeed, match a position of larger degree
back to the present one. Some absent visitor sees the hole and
its present match misses it. The [barrier lemma](SpareBarrier.lean)
then excludes the witness from the whole component.

Consequently, **until the last hole in the component is filled,
no side neighbour of any vertex in it can leave**. A departing
high would have to take every one of its side contacts into the
witness authorizing its departure.

In particular, all the holes now in one component were opened by
one swap. To see this, start at a position where a current hole
had higher degree and walk here. Take the last loss in the component.
Just before it the component was full. The remaining holes all see
the departing high and miss its replacement. The high is still
absent, since its re-entry would have filled every remaining hole.

See [component_clear, reset_or_keep and common_departure](HoleReset.lean).
These conclusions do not require the offer hypothesis.

## What two choices force

Take an offer on $D$. Write $h$ for the second high. Try replacing
$x$ by either $i$ or $j$.

1. **Both choices open the same two specified holes in $D$.**
   [Qualification](Qualification.lean) gives two fixed neighbours of
   $x$ missed by the whole pool of spares. They are in the witness
   because $x$ is high. Each loses a neighbour.
2. **An old hole can be filled by at most one choice.** It is outside
   the witness. To fill it the spare has to see it. The
   [separation of spares](PrivateSides.lean) says that different spares
   cannot have exterior contacts in the same fixed component.
   See [common_losses and one_filler](HoleFork.lean).
3. **Every revived core overlaps $D$.** Let $A$ come to life with
   $i$. Take a witness with fixed part $A$. An old hole in $A$ now
   sees $i$, so [closure at fixed vertices](FixedFour.lean) puts $i$
   in the witness. If $h$ belongs to it, take a fixed neighbour of
   $h$ in it. This neighbour lies in $D$ since $h$ was high.

   Otherwise take a third row member $y$. The new witness at $i$
   needs four of five neighbours. Missing $h$, it must take $y$.
   At $y$ it again misses $h$, so it must take every other side
   neighbour. In particular it takes a fixed neighbour of $y$ in
   the old witness. Such a neighbour exists because four release
   neighbours of a release would give a five-clique on this side.
   See [fixed_overlap and revived_overlap](HoleOverlap.lean).

Now suppose $A$ revives with $i$ and $B$ with $j$, both having been
hit before. Each old hole in $A$ survives the choice of $j$, and
likewise with $A,B$ reversed. In particular $A\ne B$.

Call a fixed vertex of one of $D,A,B$ *private* if its entire fixed
component misses the other two. The two new holes in $D$ are private
because they survive in both positions where the other cores revive.
An old hole in $A$ is private because it was present when $D$ was live
and remains when $B$ is live. The same holds for $B$.

Thus failure forces a [private triple](PrivateTriple.lean) centred at
$D$. Both $A$ and $B$ overlap $D$, and the three cores have at least
two, one and one private vertices respectively. The two in $D$ can
be in the same component. Still, the triple meets at least four
fixed components, since a point of $D\cap A$ belongs to none of
the three private components.

## Simultaneous placement

Delete a core which cannot centre such a triple in the remaining
family. Repeat, then insert in reverse order. A live core with an
offer can always be added in one swap by the preceding argument.
The condition that every nonempty subfamily admits such a deletion
suffices. The forest case follows, as does the case where the whole
family meets at most three fixed components, even if every pair of
cores overlaps.

[Offer.augment](PrivateTriple.lean) proves the one-swap assertion.
[arrange_holes, forest_transversal and colour_by_removal](HoleArrangement.lean)
give the induction and its application to the full catalogue.

## How much can two choices alone prove?

Forget graphs. Let $R(d,a,b)$ list allowed pairs of new violations.
At each violated $d$ there are two repairs, both fixing $d$. If the
first introduces $a$ and the second introduces $b$, require $R(d,a,b)$.
The [sink instance](SinkRepairs.lean) takes $R$ to be the private
triple relation, assuming an offer at every live core.

**Two repairs suffice in every system obeying $R$ if and only if
every nonempty subfamily has a member $d$ with no allowed pair in
the rest of that subfamily.** The forward construction of a solution
is the deletion argument above. For necessity, let deletion get
stuck on a subfamily $U$. Make one state for each $d\in U$, with
$d$ its only violation. At that state choose an allowed pair $a,b$
in $U-\{d\}$ and offer the two states indexed by $a,b$ as repairs.
Every repair works locally. No state solves the problem.
See [two_repairs_iff](TwoRepairs.lean), which has no graph hypotheses.

For example, take three cores, each consisting of a common vertex
and its own private pair, with all seven fixed vertices isolated.
At state $d$ put holes on the other two pairs. Moving to either other
state opens the pair at $d$ and fills just the destination pair.
This satisfies conservation, the component rule and the two-choice
test. It is an abstract set system. No BK witness is asserted.

## What remains for BK

We have neither a general supply of offers on the required cores
nor a proof that deletion cannot get stuck. With supply, a minimal
failure would have a private triple centred at **every** member.
The abstract example explains why individual swaps alone may be
misleading. A natural test is whether the three possible centres
can all be realised by critical witnesses with the same stationary
release neighbourhoods. The [complete proof](SHUFFLE.md) still
uses density.
