# A bridge left by a connected low deletion

Work in the [least counterexample](CONJECTURE_12_1.md). Throughout,
deleting a set means taking the induced graph on the remaining vertices.

## Why two pairs cannot separate

Let $R$ be any four-colorable graph with four distinct vertices
that always receive four different colors. A connected set of vertices
of degree at most four, avoiding these four vertices, cannot separate
one prescribed pair from the other. Here separation means that *no*
vertex of the first pair can reach *any* vertex of the second.

Suppose it can. Shrink it to an inclusion-minimal connected such set
$C$. It is nonempty, since we can permute colors independently on
components. Take a vertex $i$ whose removal leaves $C$ connected,
allowing an empty remainder. Restoring $i$ to $R-C$ makes a path
between the pairs. Thus $i$ sees both a vertex $u$ on the side of
the first pair and a vertex $v$ on the other side. Take as the first
side the union of the components meeting the first pair.

Color $R-C$. Permute the first side to give $u,v$ the same color.
Every list inside $C$ now has at least its internal degree many
colors, with a surplus at $i$. So this extends, and the four vertices
are still differently colored.

**Keep that surplus.** Each pair has a vertex whose color is different
from the common color of $u,v$. Interchange the colors of those two
vertices on the first side only. We can still extend, but two of the
four now agree. Contradiction.

[Two swaps and the minimal separator](../proofs/bk9-core/AgreementBalanced.lean)

## A low vertex and its remaining neighbors

Delete a low $x$. Its four neighbors have four different colors in
every four-coloring, or we could restore $x$. Let $D$ be a connected
set of other lows. Suppose the neighbors of $x$ surviving outside
$D$ do not all lie in the same component of $G-D-x$.

If every component containing one of these neighbors contains at
least two, all four survived and we have the excluded split into two
pairs. So some neighbor $y$ is alone on its side. Equivalently $xy$
is a bridge of $G-D$.
[Lean](../proofs/bk9-core/AgreementNeighbour.lean)

## The bridge lemma

Suppose $xy$ is a bridge of $G-D$ with $x$ low. Then either

* $x$ sees all of a triangle of lows in $D$, or
* $x$ sees three distinct high four-cliques. More precisely, there is
  a connected $C$ inside $D$ such that $x$ has no neighbor in $C$.
  In $G-C-y$ three distinct highs of remaining degree four agree with
  $x$ in every coloring. Each belongs to a high four-clique met by $x$.

**Proof.** Put $F=G-xy$. By edge criticality $F$ is four-colorable,
and every coloring gives $x,y$ the same color. Shrink $D$ to a
minimal connected separator $C$ of $x,y$ in $F$. The graph on $D$
was unchanged. Call $i$ removable if $C-i$ is connected.

By the [connected separator argument](CONNECTED_SEPARATOR.md), there
are at least three removable vertices. Each sees an exterior vertex
$u_i$ in the component of $x$ in $F-C$, and $u_i$ always has the
color of $x$ there. The argument uses just the forced equality and
the degree bound on $C$.

This last assertion survives in the **original** graph $G-C-y$.
Indeed, take any coloring of it. Use that coloring on the component
of $x$ in $F-C$ and a fixed coloring of $F$ on the other components.
The equality in $F-C$ now applies.
[Splicing lemma](../proofs/bk9-core/AgreementCutEdge.lean)

If $x$ has three contacts in $C$, the
[three-contact lemma](../proofs/bk9-core/AgreementDirect.lean) gives
the first outcome. Otherwise one $u_i$ differs from $x$. Both
vertices must have at least three remaining neighbors or one could
be recolored. But $x$ has lost $y$. Hence $x$ has exactly three
neighbors left and none in $C$.

Now every $u_i$ differs from $x$. It has lost $i$. If it had at most
three remaining neighbors, the
[flexibility lemma](../proofs/bk9-core/AgreementDiamond.lean) would
separate its color from that of $x$. Thus it is originally high with
exactly four neighbors left. In particular two different removable
vertices cannot give the same $u_i$.

The [mixed agreement lemma](../proofs/bk9-core/AgreementLowPort.lean)
puts each $u_i$ in a high four-clique met by $x$. The three cliques
are distinct since the $u_i$ agree in a proper coloring.
[Distinct contacts](../proofs/bk9-core/AgreementEdgeRows.lean) ·
[Bridge lemma](../proofs/bk9-core/AgreementEdgeResult.lean)

## An exclusion at every order

Suppose $x$ has no low neighbor and all the other lows form one
connected set. Take that set as $D$. The
[one-color bound](CONJECTURE_12_1.md#what-the-other-components-have-to-do)
applied to the deletion of $\{x\}$ gives at most two high cliques
among the neighbors of $x$. They cannot all be in one clique, since
that gives a $K_5$. After deleting $D$ and $x$ only the highs remain.
Their cliques are separate. We have just proved there must be a
bridge at $x$. Both outcomes of the bridge lemma are impossible.
[Lean](../proofs/bk9-core/AgreementIsolated.lean)

## A different two-component question

Suppose three **highs** in a four-colorable region $R$ always agree.
Use the original degrees to distinguish highs and lows.
Let the common color in a particular coloring be $a$.

For each $b$ different from $a$, turn the two colors separately in
the first terminal clique, the second terminal clique, and the rest
of the high cliques. Each of the three turns must fail on some low
component. The [two-contact argument](TWO_BRANCHES.md) shows that a
single component cannot stop all three. Every component stopping a
turn has all of its one-color certificates in $\{a,b\}$, since any
other class survives unchanged.

Thus if the lows in $R$ form just two components, the only certificate
for either component is $a$. This holds in **every** coloring. Rearrange
the other three colors on the highs arbitrarily, subject to properness
and keeping the positions of $a$ fixed. Both components still extend.

There is a further restriction. Let $u$ be a high colored $b\ne a$
with just one edge into one of those components. It cannot be changed
alone to another available color different from $a$. Otherwise take
the original and modified exterior colorings. In neither is $b$ a
certificate for that component. So for both there is a failing
assignment with exactly the same positions of $b$ on the contacts.
The two failing assignments differ in the presence of $b$ at just
one contact. The [single-contact lemma](../proofs/bk9-core/AgreementSignal.lean)
forbids this.

[Two necessary components](../proofs/bk9-core/AgreementCommonColour.lean) ·
[Unique color and fixed contacts](../proofs/bk9-core/AgreementUnique.lean)
