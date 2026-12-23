# Three contacts suffice

A shorter route through part of [Lemma F](BOOK_SKELETON.md). This is a paper
argument. The Lean proof is unchanged.

**Proposition.** Under the structural assumptions of `Static` in
[`StaticData.lean`](../proofs/bk9-core/Proof/StaticData.lean), if all grouped
lows lie in fours, the witness is **5-Ore**. Thus the only remaining
case for this approach to F has a low in a group of order two or three.
[The cut argument](STATIC_SHORT.md) handles those cases as well.

An uncolourable odd cycle needs the same two colours forbidden at every
vertex. Give three of its contacts different colours and it extends.
The problem is to do this simultaneously. When two leaf triangles compete
for contacts, we let them share one dummy position. Only one can use it,
so the other gets all three colours for real.

This extends the colour requests of [A353, Chapter X](../proofs/bk9-candidates/A353-v2.pdf)
and avoids the added-edge arguments of Chapter IX in these cases. We can
leave arbitrarily many low triangles in place throughout.

## The budget

Suppose a 5-critical graph of maximum degree five is not 5-Ore. Its highs
have degree five and its lows degree four. The groups are disjoint cliques
of order at most four, each containing a high. They cover the highs and
contain every high–high edge. Each low sees at most two highs outside its
group, and an outside vertex sees at most one member of any group of order
four. Suppose all grouped lows lie in fours.

Write H and L for the sets of highs and lows, s(x) for the order of a high's
group and r(v) for the number of outside highs at a low (all its high
neighbours if ungrouped). Counting exterior high–low edges and using Lemma E gives

    Σ_H (4 − s(x)) + Σ_L (2 − r(v)) = 2(|L| − |H|) ≤ 4.

Every term is nonnegative. A group of one, two or three highs costs 3, 4
or 3 respectively. Each low in a four costs at least one. Since |H| is even,
the number D of grouped lows and the small groups have just these options.

| Groups smaller than four | D | Ungrouped lows |
|---|---|---|
| None | 0, 2 or 4 | Total charge at most 4 − D |
| One edge | 0 | Cycles |
| One singleton or one triangle | 1 | Cycles |

In the last two lines the entire budget is spent. Each ungrouped low sees
two highs and has degree two among ungrouped lows, since the grouped low,
if present, uses its exterior edge on a high.

## Two tools

Colour the groups first. A *contact* is an incidence from an ungrouped low
to a group member, called its *position*. A *row* consists of the
contacts at a single ungrouped low. Write U for the graph induced by
the ungrouped lows. Each vertex has a list of at least its degree in U.
A repeated colour at one vertex gives enough slack to colour the component
greedily, finishing there.

We use the degree-list theorem of Erdős–Rubin–Taylor and Borodin in its
bad-list form. In an uncolourable component every block is a clique or odd
cycle with a fixed palette of size one less than its order for a clique,
two for a cycle. A vertex's list is the disjoint union of the palettes of
its blocks. In particular the contacts at noncut vertices of a cycle block
use only the two colours outside its palette. **Three distinct contact
colours suffice** to rule this out. For a triangle with one cut vertex of
degree three in U we may include the contact at the cut vertex too, since
its list contains the triangle palette.

A request for k distinct colours takes k different positions, disjointly
over all requests. Hall gives these positions if each request offers at
least 2k incidences, with a shortfall of one allowed in total, since a
position supplies at most two incidences. Indeed any collection needing m
positions then sees at least ⌈(2m − 1)/2⌉ distinct positions. We apply
this rule to groups of order four.

Make each group a left vertex and each request a right vertex, with one
edge per position to its request or to a private leaf if unused. König's
edge-colouring theorem gives the required permutations of four colours
whenever right degrees are at most four. We can also impose equalities.

* With right degrees at most three, two disjoint pairs of private positions
  can each be made monochromatic, provided each pair crosses groups.
  Prescribe colour one on the first pair, avoiding the second. Each remaining
  left vertex has at least three available edges against right degree three.
  Hall completes colour one across the left side. In the residual graph
  prescribe colour two on the second pair and repeat, now with three edges
  per remaining left vertex. Finish by König.
* We can also forbid colour one on up to two further private edges in
  the first matching. Indeed n remaining left vertices offer at least
  3n − 2 available edges, more than 3(n − 1).
* With just one private pair and no bans we may allow one right vertex
  of degree four if it has a neighbour outside the two prescribed groups.
  Hall still covers the remaining left vertices since 4n > 3(n − 1) + 1.
  If the exceptional vertex was missed, switch its available neighbour's
  matching edge to it. Now König applies to the remainder.

## Fours with no grouped lows

Here U has minimum degree two and total excess Σ(d_U − 2) at most four.
Ignore components that are always degree-choosable. Request three colours
on each isolated cycle component from its at least six contacts. A K₄ block
uses all four units of excess, so is a whole component. Request two colours
on its four contacts, contradicting a common three-colour list.

Otherwise blocks are edges or odd cycles. A component with c cycles costs
2(c − 1) by counting edges. Thus at most two components have several cycles.
Each has at least two leaf cycles. A long leaf supplies at least eight
noncut contacts for a triple. For the remaining components use these rules.

* **Two cycles joined by a path of positive length.** Each leaf triangle
  offers five contacts including the one at its cut vertex. Give the two
  requests a single shared dummy position, once at each. Hall now gives
  both triples, and at least one is real. Discard the other.
* **Two triangles meeting at a vertex.** Force equality between a noncut
  contact on each triangle. Their palettes at the shared vertex would have
  to be complementary, so this suffices. On each side there are four
  incidences, at most two from any group. Split the groups into two classes
  giving two incidences each on the first side. Take a class giving at least
  two on the second side and its opposite on the first. These are two
  one-position requests for a private pair.
* **Three cycles.** No second complex component remains. One leaf with a
  degree-three cut vertex suffices, using five contacts for a triple and the
  allowed shortfall. Otherwise both leaf cuts have degree four and exhaust
  the excess. Each leaf cut either joins two cycles or sends out two
  bridges. The latter would leave two branches each needing another leaf
  cut, impossible. The middle cycle has a noncut vertex. Take one of its
  contacts and any two incidences from an adjacent leaf outside that
  contact's group. As before request one position on each side and equate
  them. This uses the allowed shortfall of one.

All requests coexist by Hall. The private pairs use the first equality
rule. Thus every component extends.

## One adjacent pair of highs

Let the pair be a,b. All other groups are full high fours. The budget is
spent, so U is a union of cycles. Ignore even cycles. Each ordinary high
has two contacts, and a,b have four each. Give each odd cycle three slots.
An ordinary high can fill one slot globally. Each of a,b can fill two,
at most one on any given cycle.

For any family of cycles its supply is the number of distinct incident
ordinary highs plus, for each of a,b, the smaller of two and the number of
cycles it touches in the family. This is precisely the capacitated Hall
test (cut the network from cycles to positions, with unit arcs and the
stated position capacities). Half the contact count suffices, except that
an exceptional high touching only one cycle in the family may lose half a
unit for three contacts or one unit for four. A cycle of length at least
five pays for both losses. On triangles the supply is integral, so failure
needs **both** exceptional highs to hit all three vertices of a triangle
and no other cycle in the family.

These triangles are different, since a common one gives a K₅. Thus the
triangle A hit by a has only ordinary contacts opposite a. Allow a two
slots on A. This repairs every deficient family, since a has only four
contacts and hence only one such triangle.

Now edge-colour the ordinary positions as above, so those selected on any
cycle have different colours. It remains to assign a,b two different colours.

* If a was used twice on A, give it the colour of any opposite contact
  there. This gives slack. Every other cycle still needing attention has
  selected b and two differently coloured ordinary positions. Failure pins
  the two-colour set and then b's colour by its neighbour's other contact
  (a is fixed). At most two cycles each forbid one of the three choices.
* Otherwise consider all twelve ordered pairs of distinct colours. Every
  cycle requesting an exceptional high forbids at most three pairs. With
  two selected ordinary colours the bad set of colours is fixed. If both
  highs occur there are at most two orders, and if only one occurs its
  colour is fixed by its partner on a row. With both highs selected, look
  at the selected ordinary position's row. An ordinary partner fixes the
  set or gives slack. An exceptional partner forces the *other* exceptional
  high to copy the ordinary colour in any failure.

  There are at most four such cycles. To cover all twelve choices would
  require four single exceptional requests, each seeing just one of a,b.
  But then each high has at least two colours left, so they can be made
  different.

The adjacent-pair argument did not need single contact with a four.

## Fours containing lows

Suppose all groups are fours and D is positive. Let z count grouped lows
whose single exterior edge does not go to a high. Put δ = Σ_U (2 − r).
Then D + z + δ ≤ 4 and is even. A high adjacent externally to a grouped
low is *special*. It has at most one contact with U. To enforce the
intergroup edges append the grouped low to the right vertex of its special
high. An unused special high gets a private star with its one or two low
neighbours. A selected special high in a triple creates a right vertex of
degree four, so use at most one per triple.

For any triple offering at least five incidences, take one special position
if offered and fill the rest from ordinary positions. With k special
incidences among m contacts, this leaves m − k offers for two slots if
k > 0, and m offers for three otherwise. Grouped lows meeting U count as
ordinary. They have no intergroup conflict.

**D = 4.** All ungrouped components are cycles. With at most four special
incidences overall, six offers per cycle suffice by Hall, even with three
specials on one triangle (the single allowed shortfall). The only difficulty
is four on one triangle. Some row then has two special contacts. Make them
a private pair in colour one and forbid one on their two grouped low
neighbours. All other cycles have ordinary triples.

**D = 2.** If z = 2, then δ = 0. Either the grouped lows meet each other
(use a separate right vertex for their edge), or they both meet U. In the
latter case U consists of cycles and one path, possibly a singleton, since
each vertex v has degree 2 − |N(v) ∩ grouped lows| in U. At one
end equate its grouped low with one of its two high contacts, a free
private position and a one-slot request from two incidences. Single contact
ensures distinct groups. The cycles take ordinary triples.

If z = 1, then δ = 1. The single edge to U and the single missing high
contact either cancel at one vertex or give a vertex of degree one and
another of degree three. Thus besides cycles there can only be a cycle
with a pendant path. Its cycle offers at least five contacts including the
one at the cut vertex. The triple rule applies, with at most one special.

If z = 0, U has minimum degree two and excess zero or two. Besides cycles
there may be two cycles meeting at a vertex or joined by a path. Unless
they are two triangles meeting at a vertex, one leaf offers at least five
contacts. Use the triple rule. There are at most two special incidences,
so only the leaf can have a shortfall, of at most one.

### The two triangles

Call the two pairs of noncut vertices the wings. As before it suffices to
equate positions from different groups on opposite wings. An equated
special position is kept private and its grouped low neighbour forbidden
colour one, in place of appending that neighbour.

* If a special touches a wing, use it and request one of at least two
  incidences on the other wing outside its group. Even if this selects
  another special we can impose both bans. The other cycles use ordinary
  triples, discarding at most one special incidence.
* Otherwise if at most one special incidence occurs on the odd cycles,
  discard it and proceed as for D = 0. If both occur on the same odd
  cycle, equate the two contacts on a row with a special. The other
  contact, if ordinary, costs a single one-slot request from one incidence.
  The wings use the second private pair. No degree-four request is needed.

It remains that two different odd cycles each have one special. We will
use just **one** of them in a triple, discarding the other. This costs at
most the single shortfall. The only condition to check is that the
degree-four request has a neighbour outside the two groups of the wing
pair. For i = 1,2 let Pᵢ be the two groups of the special and its grouped
low neighbour on the i-th conflict edge.

If a wing offers two incidences outside Pᵢ, we can use special i. Indeed
take two such incidences and seek two on the opposite wing avoiding their
groups. If this fails, at least three opposite incidences are in those
groups, hence outside Pᵢ. Reverse the wings, taking two of those three
in a single group, which leaves at least two on the original wing.

Thus each wing sends at least three contacts to each Pᵢ. If the pairs
differ, they overlap in one group, which supplies two incidences on each
wing. Its two positions other than the two conflict endpoints are therefore
used up entirely on the wings. Use special 2 in the triple, discarding
special 1. Pool the two contacts in P₁ outside the common group, one
from each wing, for a single slot. After selection take a position of the common group on the
opposite wing. The wing pair is P₁, which misses one group of P₂.
The common-group positions never compete with any triple.

Finally suppose P₁ = P₂ = P. Four positions of P are conflict endpoints.
The remaining four supply at least six wing incidences. If fewer than two
of these positions also touch the first cycle, its two ordinary selections
cannot both be in P, so use special 1 and the usual wing pair. Otherwise
exactly six incidences go to the wings, three per wing, and two positions
are devoted entirely to the wings. These two together touch both wings
since four incidences cannot fit on one. Pool the two incidences outside
P for one slot, then take a devoted position on the opposite wing. Use
special 1. This settles all fours.

## One odd group of highs

There is just one grouped low y, in a four, with an exterior high neighbour
t. As before, request three slots on each odd cycle and colour the fours
first. If t is in a four, append y to its right vertex. If t is in the
small group, the colour of y forbids one colour at t.

For a singleton a allow three slots in total, or two if a = t, at most one
per cycle. Capacitated Hall works. Relative to half the contact count the
loss is at most half a unit unless four or five contacts lie on one cycle,
which then has length at least five. Each selected slot forbids at most
one colour at a, since two selected ordinary colours determine the bad
pair and a row containing a determines its order. Thus a colour remains.

### A triangle of highs

Call its three members exceptional. Each has three contacts, or two if
it is t. Say a high is *heavy* if it sees a whole low triangle in U.
First suppose at most one is heavy. Give each exceptional high two slots,
only one if it is t, with at most one per cycle and **four in total**.
For any family of cycles, the exceptional supply is the sum of their three
individual supplies capped at four, by the same cut test with one common
exit. Before capping, a loss against half the contact count requires
three contacts of one high on one cycle and costs half a unit. A cycle
of length at least five pays for all three possible losses. On triangles
alone at most one heavy high can cause a loss. When the cap binds, the
loss is at most half a unit since there are at most nine exceptional
contacts. Integrality gives Hall.

Consider the 24 injections of the three highs into four colours. A cycle
selecting all three succeeds. A cycle selecting two forbids at most six
injections. Indeed a third exceptional high present ensures success, and
the selected ordinary contact's partner either fixes the bad pair with it
or forces one of the selected highs to copy its colour. In the former
case at most four injections fail.

A cycle selecting just x from the triangle has two different selected
ordinary colours. To prevent failure it suffices to avoid one condition
charged to x, of one of the forms

    x = i                 (six injections)
    {x,z} = {i,j}         (four injections).

Here letters stand for colours of exceptional highs. Use the first form
if x has an ordinary partner anywhere on the cycle. Otherwise use the
second with an exceptional partner z. Count the possible conflict at t
as a first-form condition charged to t. Thus each high is charged at most
twice. A cycle selecting two uses two slots but gives only one condition.
With at most four conditions, covering all 24 would require four disjoint
six-element conditions. These would be four single-colour bans charged at
most twice per high, impossible by Hall on the remaining colour lists.

Only five conditions remain to consider. This requires t exceptional and
four cycles each selecting just one exceptional high. The following count
is included to make the last use of the fourth colour explicit.

* With no pair conditions the colour lists have size at least two and
  one has size at least three, so Hall applies.
* With one pair condition charged to x, x has at least three available
  colours. Try a colour outside the forbidden pair. This extends unless
  the other two lists are the same two-set containing that colour.
  In this exceptional case choose any colour for x outside that common
  two-set. The other two highs can exchange colours, so the forbidden
  pair involving x can be avoided.
* With two pair conditions the three single bans split 2+1 or 1+1+1.
  Repeated bans can be made distinct at a vertex by strengthening the
  restrictions. For 2+1, at least eight injections survive (two choices,
  then at least two, then two). Equality requires the lone ban to be one
  of the double bans. A pair condition removing four survivors must
  involve the twice-banned vertex and use its two remaining colours.
  It must also involve the singly banned vertex, since otherwise that
  vertex could take its banned colour among the four injections. Thus
  two such conditions cannot remove disjoint sets of four.
  For 1+1+1, if the bans differ, inclusion-exclusion gives at least ten
  survivors. If all coincide there are six, and each pair removes at most two.
* Three pair conditions and two single bans can cover only by disjointness.
  If the single bans are at different highs they must forbid the same
  colour. Every pair condition must then involve both highs and avoid
  that colour, giving five charges on two highs. Otherwise both bans are
  at t, say colours 1 and 2. A disjoint pair condition involving t must
  specify {3,4}, and one missing t must specify {1,2}. Thus all three
  possible pairs of highs must occur. This needs contacts at t on two
  pair cycles and on its single-ban cycle, but t has only two contacts.
* Four or more pair conditions remove fewer than 24 injections in total.

### Two or three heavy highs

Heavy highs see different triangles, since a shared triangle gives a K₅.
They have no other contacts. If all three are heavy, ask for two distinct
ordinary colours opposite each heavy high, from three incidences. Add one
dummy position available to all three requests. Any subfamily of m such
requests falls short by at most ⌊m/2⌋ ≤ 1 position even together with
the ordinary cycle triples. Thus Hall applies, with the dummy counted
directly as one position. At most one triangle may still need its high to
copy an ordinary colour. Do that first and complete the injection.

Otherwise write a,b for the heavy highs and c for the third.

* If c misses both heavy triangles, ask for two ordinary colours opposite
  a, from three offers. On all other cycles except b's triangle allow c
  two slots in total, or one if c = t, at most one per cycle. Its supply
  can lose half a unit only on a cycle of length at least five, which
  pays for this loss. Thus only a's request can leave a deficit of half
  a unit and integrality gives Hall.
  If needed, fix b to copy an opposite colour. At c the slots, the
  possible ban from y and the colour of b forbid at most three colours.
  Finish with a.
* If c meets either heavy triangle, each triangle it meets can be
  secured by one ban at c. Indeed at least one opposite contact is
  ordinary, and failure requires all opposite colours equal. On a missed
  heavy triangle fix its high to copy an opposite colour. This gives
  at most two restrictions on c so far. Outside the heavy triangles c
  has at most two contacts. If at most one, ignore it, using the single
  shortfall for ordinary triples. If two, then c differs from t and one
  slot at c suffices by the half-count. Either way at most one further
  colour is forbidden, including the possible conflict with y. Complete
  the injection freely.

This finishes the odd group and the proposition. ∎

## Scope

In particular, if every low sees at most two highs **in total**, take the
components of the highs themselves as groups. The proposition applies
whenever these are cliques of order at most four and the single-contact
condition holds for the fours. Thus a non-Ore example for the stronger
[high-clique conjecture](HIGH_CLIQUES.md) would need a low seeing at
least three highs. This leaves the conjecture open.

[Local checks](../research/check_three_contacts.py) enumerate the contact
patterns for the twelve ordered pairs, the wing choices
and the five-condition count. They are independent checks of these steps.
The proof above does not rely on computation.
