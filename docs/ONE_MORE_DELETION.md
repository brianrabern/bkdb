# One more deletion

The [three contacts theorem](DIRECT_CONTACTS.md) gives three vertices
forced to agree. Two of them are high and each has four neighbors left.
The [Ore argument](AGREEMENT_ORE.md) needs one of them to have only
three. Here is a situation in which we can make the extra deletion.
The result is local. There is no criticality assumption.

> **Single deletion.** Let $R$ be a four-colorable graph. Suppose that
> $x,y,z$ are distinct vertices of degree at most four and have the same
> color in every four-coloring. Suppose that two disjoint connected sets
> $D,U$ outside these vertices have no edge between them. Each set has
> a neighbor of each of $x,y,z$, and every vertex of the two sets has
> degree at most four in $R$.
>
> Then for some cyclic ordering $(i,j,k)$ of $(x,y,z)$ there is a
> neighbor $v$ of $i$ such that $i,j$ still agree in every four-coloring
> of $R-v$. Their degrees there are at most three and four respectively.

[Lean statement and proof](../proofs/bk9-core/AgreementStep.lean) ·
[Application to the three mates](../proofs/bk9-core/AgreementIntersection.lean)

In fact the starting degrees of all three must be four. The sets need
not be components. They can have edges to the rest of the graph, and
the numbers of contacts with the three vertices are unrestricted.

## Two colors and three lists

Call a list assignment on a connected graph *blocked* if every list has
at least the degree many colors and there is no coloring from the lists.
We use the [degree-list argument](ONE_SHORT.md#follow-one-color).
All lists are tight. At a cut vertex the two sides partition its list
into disjoint lists, each giving a blocked assignment on its side.
A block without a cut vertex has identical lists.

One consequence is that two blocked assignments cannot change membership
of a color at exactly one vertex. Split at a cut vertex. If membership
changes there, the change goes to one side. If it stays the same there,
a transfer between sides introduces two changes, one at each copy of the
cut vertex. In either case a single change gives a single change in some
smaller piece. This is impossible on a block, including a singleton
whose list is empty.

We need a version for three assignments.

> **Minority lemma.** Let $L,M,N$ be blocked assignments on the same
> connected graph. Suppose they agree outside two colors $a,b$.
> Mark a vertex when $M,N$ agree about membership of $a$ and $L$
> disagrees. There cannot be exactly one mark.

Split at a cut vertex. On each side the three assignments still agree
outside $a,b$. Indeed a change in another color could occur only at
the cut vertex, which we just ruled out. By tightness the number of
colors from $a,b$ on each side at the cut vertex is fixed. If it
changes its choice, that side has exactly one of the two colors.
Consequently a mark at the cut vertex goes to exactly one side.
At an unmarked cut vertex either neither copy is marked or both are.
Two marks arise if the list contains both colors and the sides
exchange them in the first assignment alone. Again a single mark descends to a smaller piece.
On a block the mark is constant, and on a singleton there is none.

[Lean proof](../proofs/bk9-core/AgreementSolo.lean) ·
[The calculation at a cut vertex](../proofs/bk9-core/AgreementMinority.lean)

## When there is one contact each

Color everything outside the two pieces. Each vertex of a piece has
at least its internal degree many available colors. If the piece is
blocked, its exterior neighbors at any one vertex all have different
colors, by tightness. Thus changing just one exterior vertex with one
contact cannot leave the piece blocked. Otherwise membership of its old
color would change on exactly one list.

For a moment consider two agreeing vertices $x,y$ each having one
contact in each piece. Fix a coloring off the pieces and off $x,y$.
Write $A,B$ for their available colors. They have at least two each.
The vertices are nonadjacent, so any choice from $A$ and $B$ is legal
before restoring the pieces.

A piece can block at most one **unordered unequal pair**, possibly in
both orders, or it can block equal choices. Indeed in two failures
the set of colors occurring just once on $x,y$ is the same. Otherwise
some color changes at just one contact. Thus $A=B$. If a color in
$A$ were absent from $B$, pairing it with two members of $B$ uses up
both pieces. Pair a second member of $A$ with a different color from
$B$ to get a third unordered pair. Interchange the roles to get the
reverse inclusion. Three common colors would also give three pairs.
So both lists are the same pair. In particular both vertices have
degree four. This last conclusion also holds with repeated contacts,
by shrinking each piece to a shortest link between the two vertices.

Now assume **each of the three** has one contact with each piece.
Start with a coloring of $R$ and erase the pieces. The common color
is $a$. The two-vertex argument gives the same alternative $b$ at
all three. No two of the three are adjacent, so we can change any
subset to $b$. Every nonconstant choice must fail on a piece.

Consider changing just $x$, then $x,y$, then just $y$. Consecutive
choices must fail on different pieces since they differ at just one
contact. Thus the first and last fail on the same piece. Repeating
with $x,z$ shows that **the three single changes fail on one piece**.

In that piece the three contact vertices are distinct. If two coincided,
changing the third would leave a repeated exterior color. Compare the
three blocked lists, in the order $x,y,z$ changed. Membership of $b$
marks exactly the contact with $x$. At this contact no fixed neighbor
has color $b$, since that would give a repetition when $x$ changed.
The same holds at the other two. This contradicts the minority lemma.

[Lean proof for one contact each](../proofs/bk9-core/AgreementTripod.lean) ·
[Three single changes](../proofs/bk9-core/AgreementThree.lean)

## What happens if a contact repeats?

Assume the single deletion conclusion fails. For each cyclic pair,
say $x,y$, deleting any neighbor of $x$ now permits a coloring
separating $x,y$. Take two separated pieces touched once each by
$x,y$, with $z$ outside them. We claim that

> $z$ misses every vertex essential to connecting $x$ and $y$ inside
> either piece.

Let $W$ be the exterior with $x,y$ also removed. Fix a coloring of $W$.
As above $x,y$ have the same two available colors. One piece must
block a diagonal choice, since at least one common color differs from
the color of $z$. Consequently the other piece blocks both unequal
orders. **Each piece sometimes has this second role.** Delete its
contact with $x$ and take a separating coloring. Restrict away from
the entire piece. The other piece is colored, so the deleted piece
must be the one blocking the unequal orders.

Here is why the color of $z$ belongs to the available pair in every
coloring of $W$. Assign integer weights to the vertices of a piece
so that each nonsingleton block has sum zero. We may prescribe weight
one at its contact with $x$. Start at that vertex and extend through
the blocks, offsetting the incoming weight at one other vertex of each
new block. For any color the sum of the weights at the lists containing
it is zero in a blocked assignment. This follows by splitting lists
at cut vertices and using identical lists on blocks. Equivalently the
sum over exterior edges carrying that color, weighted at the interior
end, is the total weight of the piece. Here we use that the exterior
colors at any vertex are distinct in a failure.

Compare the two blocked unequal orders when this piece has that role.
The two contact weights must be equal, hence both one. So this piece
can never block two distinct diagonal choices in a fixed exterior
coloring. The weight of one color would change by two. This holds for
each piece. Therefore precisely one diagonal choice extends, and its
color must be that of $z$. **Every coloring of $W$ extends to $R$.**

Choose the exterior in which the piece under consideration blocks
both unequal orders. Compare membership of the color of $z$.
It changes at the two contacts if distinct. Neither can see $z$, by
the prohibition on repetitions, which also handles coincident contacts.
If a vertex between the contacts separates them and sees $z$, its list
omits that color in both assignments. Split there. Both copies still
omit the color. On the side containing the first contact the color has
changed exactly once, impossible. This proves the claim.

Finally shrink each of $D,U$ to a minimal connected set touching
all three. If $z$ has two contacts in the first, **the whole first
set is needed just to join $x,y$**. Otherwise grow a proper connected
subset joining them one vertex at a time until just one vertex is
missing. It still meets $z$, contrary to minimality. Thus $x,y$
each have one contact there, as can be seen by taking a shortest
link. Shrink the second set to a shortest link for $x,y$ too.
The claim forbids any contact from $z$ into the first set. Cyclically
there can be no repetition. This leaves the one-contact case already
excluded.

[Weights](../proofs/bk9-core/AgreementWeight.lean) ·
[Reversal](../proofs/bk9-core/AgreementReverse.lean) ·
[Extension](../proofs/bk9-core/AgreementLift.lean) ·
[Essential vertices](../proofs/bk9-core/AgreementAvoid.lean) ·
[Minimal sets](../proofs/bk9-core/AgreementTree.lean) ·
[Assembly](../proofs/bk9-core/AgreementSeparate.lean)

## Consequences for Conjecture 12.1

In a least counterexample take a proper induced subgraph $R$ and
three agreeing vertices that each lost a neighbor. Two separated
connected sets as above would force all three vertices to be high
in the original graph, by the degree-four conclusion. The single
deletion would then give the [Ore argument](AGREEMENT_ORE.md).
In particular among the components of the vertices of remaining degree
at most four, after setting the three terminals aside, **at most one
component can meet all three**. Apply this to the three mates after
deleting their triangle.

Two further restrictions hold in a least counterexample.

* For just two agreeing exposed highs, there are at most two pairwise
  separated connected sets of original lows reaching both. Shrink
  each to a shortest link. With three links the same palette argument
  applies, since each list has at least three colors and each piece
  still blocks at most one unequal pair. Each end has at most one
  neighbor left off the links. The [critical witness](AGREEMENT_ORE.md)
  supplies a high neighbor at one end. Hence the two remaining
  neighbors agree in every coloring of the exterior. They are distinct
  by clustering. The high neighbor cannot be in a high four-clique,
  since this would put the adjacent end in it despite its three low
  contacts. The [mixed agreement lemma](DIRECT_CONTACTS.md#if-a-low-and-a-high-agree)
  forces the other neighbor to be high too. But neither can have a
  high neighbor left, by clustering, contradicting the witness for
  this smaller agreement. [Lean](../proofs/bk9-core/AgreementDescent.lean)
* With a third agreeing vertex, if $x,y$ share a remaining neighbor
  $u$, every connected set of lows linking them away from the third
  vertex meets $u$ or a neighbor of $u$. Otherwise use $u$ alone as
  one piece and a shortest link in the other. An equal choice always
  extends across $u$, so deleting the link must preserve agreement.
  [Lean](../proofs/bk9-core/AgreementGate.lean)

There is also a [stronger path theorem](EXTERIOR_PATHS.md) when
a third vertex agrees. Once two separated induced low paths avoid
the third vertex, every further low path between their ends must
meet one of them internally, even if there are edges between paths.

These are conditional results. We have no proof that a pair of
separated sets reaching all three must exist. One connected region,
connections through vertices of remaining degree five, and graphs
without a known agreeing triple remain obstacles. In particular the
argument with a singleton does not dispose of two adjacent common
neighbors. The conjecture is open.

Run `lake build LowSplit ForcedEdge` then `lake env bash verify-agreement.sh`
in `proofs/bk9-core`. The script includes the dependency and axiom checks.
