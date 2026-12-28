# How agreements can vary together

There is a useful way to ask how much a connected piece of a graph can
demand from the rest of a coloring. **Pair the colors.** At each contact
allow either the present color or its mate. A contact can occur repeatedly.
The same choice applies at every occurrence.

Here is the surprising part. If a coloring of the contacts extends over
the piece, we can protect the extension by keeping **just two contacts**
in step. Everything else can change independently within its pair. The
coloring *inside* the piece may have to change completely.

The hypothesis is that each vertex of the piece has degree at most the
number of colors, counting the edges to the outside. This is precisely
the situation of the lows in Brooks' theorem and in
[Conjecture 12.1](HIGH_CLIQUES.md#2-the-conjecture).

There are two consequences in maximum degree five. Call the vertices of
degree five **highs** and all others **lows**. Write $h$ for the number
of highs. No hypothesis on the graph induced by the highs is needed.

* In a four-colorable graph, at least $2^{h/3}$ distinct colorings of
  the highs extend to the whole graph.
* In a vertex-critical five-chromatic graph, delete any component $T$
  of the lows. If $b$ edges leave $T$, at least $2^{(h+b)/3}$ distinct
  colorings of the original highs extend over the remaining graph.
  **Every one of them blocks $T$.** From any of these colorings, if
  $b>0$, we can reach another by changing **at most five highs**.
  We put no bound on the number of lows that change.

[Lean checks the local theorem](../proofs/bk9-core/PairClosure.lean)
and [both graph conclusions](../proofs/bk9-core/PairGraph.lean).
The count concerns labeled colors. Two extensions with identical colors
on the highs count just once. The results give necessary conditions for
a counterexample to the conjecture. The conjecture is still open.

## Why two contacts suffice

Let $U$ be a nonempty connected piece. At each vertex $v$ there are
$d_U(v)$ internal edges and a set of outside neighbors $H(v)$ with
$d_U(v)+|H(v)|\le q$. An assignment at the contacts blocks $U$ if the
remaining lists admit no coloring. The contacts themselves need not be
properly colored for this definition.

Fix a partition of the palette into pairs and singletons. Prescribe for
each contact the part containing its color. A binary choice selects the
actual color at each paired contact.

**Pairwise theorem.** If every two proposed choices occur together in
some blocking assignment, there is a blocking assignment realizing them
all, provided the family of blocking assignments is nonempty. The assertion includes the one-coordinate tests. Equivalently, if
any blocking assignment exists, the complete set of blocking assignments
is described by equations
$$
                   x_i\mathbin{\oplus}x_j=\epsilon_{ij}.
$$
Here the variables record switches from a fixed reference. Each equation
concerns contacts in the same color pair. A component of the resulting
equation graph has one free bit.

Here is a proof that also constructs the equations. Start with one
blocking assignment. At any vertex a repeated outside color would give
a list longer than the internal degree. Coloring toward that vertex
would finish. Thus every vertex has total degree $q$ and all contact
colors at a vertex are distinct.

Use the [degree-list decomposition](SIGNED_CONTACTS.md#follow-one-color).
At a cut vertex the colors forbidden by the two sides partition its
list. On a block the residual lists all coincide. Hence each block $B$
has a palette of size its degree in that block. At each vertex the
incident block palettes and the individual contact colors partition
all $q$ colors. Conversely any such partition with the prescribed
palette sizes blocks the piece. On each block a palette of this size
already failed in the reference assignment, and renaming colors
preserves failure. At a cut vertex, whichever color we choose belongs
to one side's blocked palette. Induction proves the converse.

Fix one color pair. At each vertex exactly two places are devoted to
the pair. We know how many of the two come from individual contacts.
**The number contributed by each block is forced.** In an end block
read the number at a noncut vertex, then subtract this contribution
at its attachment and continue. An isolated vertex needs no blocks.

A block contributing both colors cannot change its contribution.
A block contributing one has a single binary choice shared by all
its vertices. At a vertex with two separate places the two colors
must differ. Therefore the two places must switch together relative
to the reference assignment. Join them. This includes places supplied
by contacts. Identify repeated uses of any contact.

Every union of connected components of these joins can switch, and
these are all the possibilities. Forgetting the block choices just
retains the equalities between contacts in each component. Restoring
the original binary labels gives the displayed equations. This proves
the theorem. The no-contact case has only one assignment.

**Protection.** Start instead from an assignment which extends. Either
every switch extends, or some equation just obtained is violated. Keep
its two contacts switching together from the present assignment. The
equation remains violated. This single condition protects the entire
piece.

**Simultaneous choice.** For several pieces make the same pairing
everywhere. To protect a given coloring, take one such condition per
piece and take their union. To find a coloring from scratch, discard
pieces which can never block and choose one equation to *violate* per
remaining piece. Such a choice works exactly when its parity
requirements are consistent around every cycle. Necessity follows by
choosing a violated equation from a solution. Sufficiency follows by
propagating bits along a spanning forest. A piece which always blocks
has no equation to violate. Edges among the outside vertices also
require their own properness constraints.

## Keeping two solutions at once

There is a trap in using a protecting pair. It preserves one solution
but may exclude the very solution we are looking for.

Consider a single low vertex seeing $0,0,2,3$. Pair 0 with 1 and
2 with 3. The assignment $0,1,2,2$ also extends. The first relies on
agreement at the first two contacts, the second on agreement at the
last two. No single binary parity check valid at both protects the
vertex. For a check between the two pairs we can always arrange a
rainbow satisfying the check. But keeping the total number of flips
even protects the vertex and retains both assignments.

**Four-contact theorem.** Measure switches from a fixed extendable
assignment. Every other extendable assignment lies with it in a
space protected by one homogeneous parity equation on at most four
contacts. Every switch satisfying that equation extends.

Indeed take protecting pairs $x,y$ in the first assignment and $u,v$
in the second. If either pair protects both, use it. Otherwise the
two sufficient conditions, in coordinates based at the first
assignment, are
$$
       s_x\oplus s_y=0,\qquad s_u\oplus s_v=1.
$$
Their left sides are both zero at the first assignment and both one
at the second. Require them to be equal. One of the two protections
then applies. If no assignment can block, use the empty equation.

This gives a converse to the path test. Start with an extendable
assignment on the highs, retaining any family of low components.
Include the switch equalities for high edges whose ends have paired
colors. Say that a check is valid for a piece if every switch
satisfying it lets that piece extend. Use homogeneous checks with
zero, two or four terms. We may choose different checks for different
pieces.

**Forced agreement.** Two switches must agree in every simultaneous
extension within this pairing if and only if *every* selection of
one valid check per retained piece, together with the high edges,
implies their equality.

One direction holds because satisfying the selected checks suffices.
For the other, take any proposed extension. The four-contact theorem
chooses checks preserving both the base assignment and the proposed
extension. Thus the union of the solution spaces of these linear
systems is **exactly** the set of extendable switches. This is
[formalized in Lean](../proofs/bk9-core/PairSpan.lean).

Over the binary field this says the required equality belongs to the
row span of every selection. In particular, use only two-contact
protections. Their graph must connect the two switches, since otherwise
we can flip one component. Connectivity for those selections alone
is merely necessary. Four terms give the converse as well.

In a critical graph with one omitted low component, take any equation
of its blocking assignment from the pairwise theorem. Every selection
on the other components has to imply that equation. For example, if
the omitted piece is a single low vertex, its four neighbors must have
four different colors. In each pairing the two corresponding pairs
of neighbors must stay connected. These demands hold for every
choice of the protections and at every exterior coloring.

All of this keeps the color pairs fixed. There is no assertion of
pairwise sufficiency for arbitrary changes of palette.

## Count the switches, not the extensions inside a piece

Take any extendable coloring of the highs. We may also leave out a
specified set of low components. Let $b$ be the total number of edges
from the highs to the omitted components. The degrees and the word
'high' always refer to the original graph.

There are three ways to pair four colors. For each pairing draw a graph
on the highs.

1. Join adjacent highs whose colors are paired. This keeps the high
   coloring proper.
2. For each retained low component that some switch can block, add one
   protecting edge. Only one is needed, however many contacts there are.

Switching any union of components of this graph gives another
extendable coloring. We can choose different protecting edges for
different pairings. The following budget holds for **every** choice.

**Budget.** A retained piece with $m$ contacts costs at most $m/2$
edges across the three graphs together.

There is nothing to prove if no switch can block it, or if $m\ge6$.
Otherwise a blocking assignment makes the piece a Gallai tree with
total degrees four. By the [boundary lemma](LOW_SLIDES.md#why-count-components),
below six contacts it is a single vertex or a four-clique, each with
four contacts.

* To block a single vertex the contacts must be rainbow. The present
  assignment has a repeated color. Its mate must be absent for a
  switch to make a rainbow. If there are fewer than three colors
  present, a rainbow requires exactly two doubled colors, each paired
  to a missing one. Either way at most two pairings can work.
* To block a four-clique all four contacts must agree. At present at
  least two colors occur. They must be paired, so at most one
  pairing can work.

Write $k_i$ for the number of components of switch graph $i$, counting
isolated highs. An edge between highs is counted exactly once. Each
edge from a high to a retained low pays half. The total number of
edges in all three graphs is therefore at most $(5h-b)/2$. Consequently

$$
                k_1+k_2+k_3\ \ge\ 3h-(5h-b)/2=(h+b)/2.
$$

This is the structural statement. **At every extendable coloring**
one of the pairings admits at least $\lceil(h+b)/6\rceil$ independently
switchable parts. When $b>0$ one of those nonempty parts has size
less than six. The same argument gives at most six when $b=0<h$.

## How many different colorings?

Let $N$ count the extendable colorings of the highs. At a coloring $f$
let $n_i(f)$ count the extendable colorings with the same pair as $f$
at each high under pairing $i$. Then $n_i(f)\ge2^{k_i}$.

For two different pairings $i,j$, an ordered pair of colorings counted
in $n_i(f)n_j(f)$ determines $f$. At each vertex the two prescribed
pairs intersect in just one color. Thus
$\sum_f n_i(f)n_j(f)\le N^2$. Summing over the three choices of
$i,j$ and taking the arithmetic and geometric means at each $f$ gives

$$
3N^2\ \ge\ \sum_f(n_1n_2+n_2n_3+n_3n_1)
       \ \ge\ 3N\,2^{(h+b)/3}.
$$

This uses the same double count as
[Three paths around a rainbow triple](TRIANGLE_EXCHANGES.md#how-many-colorings-leave-just-the-one-defect).
As soon as $N>0$ we have the asserted lower bound. For a single deleted
piece in a critical graph, deleting even one of its vertices guarantees
$N>0$. If any of these colorings extended over the piece as well we
would have a coloring of the original graph.

## Equality and checks

In the nine-vertex Ore graph the highs are $u,v$. The low components
are a triangle and a four-clique. The triangle forces $u=v$ in color,
and the four-clique forces $u\ne v$. Deleting the four-clique gives
$b=4$ and exactly $4=2^{(2+4)/3}$ colorings on the highs. The two
highs must switch together in each of the three pairings. All three
switch graphs are trees on two vertices.

[Direct enumeration](../research/blockers/check_pair_closure.py)
checks the local pairwise closure by trying all assignments, then counts
extendable restrictions by ordinary coloring.

| Graph | Deleted piece | $h$ | $b$ | Restrictions |
|---|---|---:|---:|---:|
| Ore on nine vertices | four-clique | 2 | 4 | 4 |
| same graph | triangle | 2 | 6 | 12 |
| $X$ | all lows | 4 | 8 | 24 |
| $\Gamma$ | all lows | 4 | 8 | 24 |
| [two triangles with complementary contacts](TRIANGLE_PORTS.md#a-four-color-theorem) | none | 6 | 0 | 432 |

The last test family has a ring of $n$ highs. For each consecutive
pair add a private low four-clique, two contacts at each high. Add
one leaf at each high. The high colors must differ around the ring,
so there are $3^n+3(-1)^n$ restrictions. The script checks $3\le n\le7$.

## A projection theorem for any number of colors

The following generalization is a paper argument. Let $q\ge3$ and
put $r=q-1$ for even $q$, $r=q$ for odd $q$. In a finite $q$-colorable
graph, mark **any** set $H$ containing every vertex of degree greater
than $q$. Let $N_H$ count the restrictions of proper $q$-colorings
to $H$. Then

$$
\boxed{\displaystyle N_H^r\ \ge\
  2^{\sum_{v\in H}(2q-2-d_G(v))}.}
$$

We may mark vertices of smaller degree too. At $q=4$, for example,
a marked vertex of degree five contributes one to the exponent and
a marked vertex of degree four contributes two. In the degree-nine
setting with eight colors the contribution of a marked high is five.

**Proof.** Partition the edges of the complete graph on the colors
into $r$ matchings, perfect for even $q$, missing one color apiece
for odd $q$. For even order, put one color at infinity and the others
around an odd cycle. Pair infinity with $i$ and pair $i-j$ with $i+j$
for each positive distance up to half the cycle. For odd order
use one extra color and then remove it. A missing color stays fixed.

Work at an extendable coloring of $H$. For each matching we may
switch the vertices of $H$ individually between their assigned colors
and their mates. Use one equality for each edge in $H$ with paired
colors, and one protecting pair for every outside component which
could block. An edge of $H$ appears once across the matchings.

We claim that a component with $m$ contacts costs at most $m/2$
in total. First it costs at most $q-1$. For even $q$ this is automatic.
For odd $q$, suppose all $q$ matchings could produce blocks.
For each color $c$ take a blocking assignment from the matching
missing $c$. Its $c$-contacts are exactly the present $c$-contacts.
Keep just the blocks of the component assigned $c$ in that assignment.
At every vertex, each color thus occurs exactly once among contact
colors and incident block palettes. Each block has its required size,
since the sum of block sizes incident at each vertex is prescribed
and the end-block elimination above determines the sizes uniquely.
Hence the present assignment itself blocks, a contradiction.

It remains to consider $m<2q-2$. If a blocking assignment exists,
the component is a Gallai tree. A clique block of order $s$ contributes
$(s-1)(q-s)$ to $m-q$, and a cycle block of length $s\ge5$ contributes
$q(s-1)-2s$. These formulas follow by counting degrees and using
$|U|=1+\sum_B(|B|-1)$. No block is larger than $q$ if it is a clique,
since the graph has a coloring. Every contribution is at least $q-2$
except that of a $q$-clique, which is zero. Two such cliques cannot
meet, by the degree bound. Thus the component is a singleton or a
$q$-clique and $m=q$.

For a singleton some color is repeated. A switch can produce a
rainbow only if no color occurs three times and the chosen repeated
color is paired to a missing color. There are at most $\lfloor q/2\rfloor$
missing colors in that case. For a $q$-clique two distinct present
contact colors would have to be paired. This proves the claim.

Write $k_i$ for the number of switch components with a moving color,
excluding vertices carrying the unmatched color. Each vertex is
eligible in $q-1$ matchings. The budget therefore gives
$$
2\sum_i k_i\ge 2(q-1)|H|-\sum_{v\in H}d_G(v).
$$
Let $n_i$ count extensions on $H$ within the prescribed pairs,
as before. For any two distinct matchings the same double count
applies since two parts from different matchings intersect in at
most one color. Average over all $\binom r2$ products $n_i n_j$.
Their geometric mean is $(\prod_i n_i)^{2/r}$. Now use
$n_i\ge 2^{k_i}$ and divide the double count by $N_H$. This proves
the formula.

Deleting a low component and keeping the original marked vertices
raises the exponent by its boundary size, provided a coloring of the
remaining graph exists. More generally the same applies to any
collection of deleted low components.

One can also read off a bound on the size of an exchange. For
$q\ge4$, take $H$ to consist of the degree-$(q+1)$ vertices of
a graph of maximum degree $q+1$, then omit low components with a
total of $b>0$ edges to $H$. In any extendable exterior coloring
one matching has at least
$((q-3)|H|+b)/(2r)$ independently moving parts. Each such part
contains a vertex, and the parts are disjoint. Thus a nonempty
exchange can change strictly fewer than $2r/(q-3)$ marked vertices.
For four colors the bound is five vertices. For eight colors it
is two. The lows may have to be recolored throughout the graph.

## What remains

The two-contact theorem applies to the whole low forest at once,
with no restriction on the high components. The obstruction in
Conjecture 12.1 is now quite specific. In every coloring with a
piece omitted, all the independent exchanges must preserve the
equations of that piece. Even the exchange on at most five highs
could miss its boundary entirely. We have no proof that varying the
pairing forces a violation or an Ore separation. The nine-vertex
example shows why the existence of many colorings alone cannot do it.

## Verification

Run `lake env bash verify-pair.sh` in `proofs/bk9-core` with the pinned
Mathlib environment. The script rebuilds the dependencies and prints
the statements and axioms. The namespace is
`Reopen.Door.Clear.Tri.Signed.Binary`.

* [PairClosure](../proofs/bk9-core/PairClosure.lean) proves
  `pairwise` and `protect` for arbitrary finite palettes. It works
  directly with degree lists, splitting at cut vertices. The Lean
  proof recombines membership columns by a binary decision rule that
  commutes with complement. It does not require a supplied block
  palette or a computation of all blocking assignments.
* [PairSpan](../proofs/bk9-core/PairSpan.lean) proves `four` in
  general, then `exactGuard` and `forcedAgreement` in the graph
  setting at four colors. Reading implication as row-span inclusion
  or as connectivity is the elementary linear algebra above.
* [PairCount](../proofs/bk9-core/PairCount.lean) proves the binary
  counting and transverse partition inequalities over the naturals.
* [PairGraph](../proofs/bk9-core/PairGraph.lean) proves `simultaneous`,
  `smallMove`, `projected` and `afterDeletion`. A trace records a
  high coloring with zeros off the highs and existence of extensions
  on the retained pieces. The proof of the Gallai-tree condition
  adapts `TriRingEnds.blockedTree`.

Run `python3 research/blockers/check_pair_closure.py` from the repository
root for the independent small examples.
