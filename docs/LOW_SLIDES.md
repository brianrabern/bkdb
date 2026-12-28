# Moving a blank through the low vertices

**Theorem.** Let $G$ be a finite simple graph of maximum degree at
most five. Suppose the vertices of degree five induce a disjoint union
of four-cliques and each vertex outside any one of those cliques has
at most one neighbor in it. Then $G$ is four-colorable if and only
if it contains no $K_5$.

In particular, **the only 5-critical graph in this class is $K_5$**.
This proves the four-clique case of [Conjecture 12.1](HIGH_CLIQUES.md#2-the-conjecture)
at every order. We allow arbitrary edges among the low vertices.
The conjecture also allows smaller high components, including mixtures
of different orders. We do not settle that statement here.

[Lean checks both conclusions](../proofs/bk9-core/LowGraph.lean).

## Why count components?

In [One extra blank](ONE_EXTRA_BLANK.md), each low vertex met four
high cliques whenever a search got stuck. Each high clique had to
supply enough new low vertices to keep the search growing. With low
edges, a vertex may meet just one high clique, or none at all.
But a blank can travel along **any** low edge. So when the search
reaches one vertex of a low component it gets the entire component.

There are two things to check. Can different high cliques claim the
same low component? And can two exits from one clique lead to a
component too small to pay for both? The first question has a local
answer about two mobile ports. For the second, the only difficulty
is a four-clique of lows at the end of a bridge. Enter it from
opposite sides and look at the color missing at a third vertex.

## The reduction

Call degree-five vertices high and all others low. Each high clique
$Q$ has four *ports*, its vertices, with two low neighbors at each.
The eight low neighbors are distinct. Call them the contacts of $Q$.

Suppose $G$ is $K_5$-free but is not four-colorable. Choose a
smallest vertex set $A$ inducing a graph that cannot be four-colored.
**Keep all high cliques and all their contacts**, even those outside
$A$. Of the low edges keep only those with both ends in $A$. Write
$L$ for this graph on all the lows.

Every original low in $A$ has degree exactly four in $G[A]$, by
minimality. By [Gallai's low-vertex theorem](../proofs/bk9-core/Proof/BK9/GallaiForest.lean),
$L$ is a Gallai forest. Indeed, inside $A$ we have an induced
subgraph of the degree-four vertices of the critical graph, and the
other lows are isolated in $L$. This avoids assuming that the high
components of $G[A]$ are still four-cliques.

For a component $T$ of $L$ put

$$b(T)=\sum_{v\in T}(4-d_L(v)).$$

**Boundary lemma.** We have $b(T)\ge4$. If $b(T)<8$ and $T$ is
not complete, then $T$ consists of a four-clique joined by a single
bridge to a vertex or another four-clique.

Here is a short proof. Use the same definition of $b$ on connected
induced subgraphs, taking degrees internally. A clique of order
$1,2,3,4$ has boundary $4,6,6,4$, respectively. An odd cycle of
length at least five has boundary at least ten. In a Gallai tree
with several blocks, an end block that is an edge supplies a bridge.
So does an end block that is a four-clique, since its cut vertex has
just one edge left. In the absence of bridges, two end blocks are
cycles, triangles allowed. Their noncut vertices contribute at least
four each. Finally, splitting at a bridge gives

$$b(T)=b(T_1)+b(T_2)-2.$$

Induction gives $b\ge4$, with $b<6$ possible only for a singleton
or a four-clique. Thus if $b(T)<8$ and there is a bridge, each
side is a singleton or four-clique. This proves the lemma.

## Slides

Partially color $L$ properly with four colors. At each high clique
require a legal permutation of the four colors, one avoiding all
assigned contact colors at the corresponding ports. Also forbid a
*wall*, six contacts on three ports all assigned one color. Choose
such a coloring with as few blanks as possible. The all-blank
coloring is admissible. Suppose a blank remains.

At a blank $x$ each adjacent low vetoes its assigned color, if any.
Each incident high clique vetoes assignments that would destroy all
its legal permutations or create a wall. We use the following
[local facts](ONE_EXTRA_BLANK.md#local-facts).

* A clique vetoes at most one color. A veto of $a$ either fixes the
  port of $x$ to $a$ in every legal permutation, or $x$ is the
  exception to a panel of five matches of color $a$. In this latter
  case the omitted port is fixed to $a$, the other three are mobile
  (each can take two or more colors), and the five matching contacts
  are free (have no veto at this clique).
* There are at least two mobile ports. Each mobile port sees every
  fixed color. A fixed color can be transferred to any mobile port
  if its two contacts are ignored.

There are at most four neighbors altogether. By minimality every
color must be vetoed, so there are exactly four distinct vetoes.
This remains true after any slide preserving our conditions. In
particular a low neighbor of a blank is colored. Copy its color
into the blank and erase the neighbor. No other neighbor objects.
This proves we can move through the whole low component.

We also allow slides through high cliques. Copy the color vetoed
by $Q$ from a contact of $Q$ and erase the donor, checking legality
and absence of walls at $Q$. All other constraints pass by the
distinctness of vetoes. As before, never use $Q$ to erase a contact
on an initial *twin*, two ports with all four contacts the same color.
Start searches separately from each initial blank.

## Two mobile ports

**Protection lemma.** Mark two contacts of the same color on
different mobile ports of $Q$. Until a slide is issued by $Q$,
both marks retain their colors and both ports stay mobile.

Each mark is free at $Q$. Mobility excludes a fixed-port veto.
In a threatened wall with one mark exceptional, the other mobile
port would lie in the panel, so the two marks would have different
colors.

Suppose a slide is issued elsewhere, possibly along a low edge.
It cannot erase a mark. By the [sharing lemma](ONE_EXTRA_BLANK.md#search-from-all-starts)
the erased mark would be free at the new blank, contradicting the
four vetoes. The proof there needs only that $Q$ accepts the copied
color at the old blank, which holds for a low slide too.

It remains to check mobility. If the old blank is absent from $Q$
or has a fixed-port veto there, every old permutation survives.
Otherwise the blank is the exception to five matches. The copied
color differs from the common color of the five, so none of those
five is the donor. The same panel with the same exceptional position
persists, and all three of its ports remain mobile. This proves the
lemma. In particular, no low path from the blank can reach either
mark. Also no initial twin is ever reached. Its two ports can swap
colors as long as all four entries stay intact, and a slide through
$Q$ itself is forbidden to erase one of them.

## First visits

For every $Q$ with a reachable contact take a shortest search to
any contact $x$ of $Q$, counting all slides. Its other seven
entries are unchanged. Use the [first-visit argument](ONE_EXTRA_BLANK.md#the-first-visit-to-a-clique).

* At a threatened wall take the mate of $x$ as the exit. Two
  other ports are twins, so at most four contacts are reachable.
* Otherwise the port of $x$ is fixed to the vetoed color $a$, even
  initially. Take as exits the single occurrences of $a$ on
  initially mobile ports. Each permits a slide by transfer. With
  two fixed ports, both mobile ports see both fixed colors. With
  one fixed port, all three mobile ports see $a$. Thus we can
  choose two exits unless two ports are twins, in which case one
  exit suffices for the at most four reachable contacts. Zero
  exits would give an initial wall.

Each chosen exit can be marked initially with a partner on another
mobile port. For a fixed color this follows from transfer, and for
a threatened wall we can use a match on either twin. Claim the low
components containing the chosen exits.

Claims by **different** cliques are disjoint. Suppose $Q$ was
reached no later than $P$. The shortest search to $Q$ has made
no slide through $P$, since that requires an earlier visit to
$P$. Slide through $Q$ to one of its exits. The initial pair
protecting any exit of $P$ is still intact, so the blank cannot
reach that exit even along a low path. The same argument at time
zero excludes any component containing an initial blank from all
claims.

## Entering from opposite sides

It remains to show that two exits of $Q$ in one component require
boundary at least eight. We first record a useful local observation.

**Comparison lemma.** On a clique $R$, take a board with a blank
$z$ at which $R$ vetoes some color. Fill $z$ in two admissible
ways. If $R$ vetoes a color at the same other contact $w$ in both
boards, the two vetoes agree. When $z$ is absent from $R$ this is
immediate.

Indeed, a wall threat at $w$ either omits $z$ and persists or
uses $z$ as a match. In the latter case $z$ is free, impossible
since its veto depends only on the other entries. Thus for differing
vetoes both would have to be fixed-port vetoes. If the veto at
the blank was itself a fixed-port veto, both fillings preserve
every permutation of the blank board. If it was a wall threat,
both fillings preserve the five matches. Only the omitted port
can be fixed and it retains its color. This proves the observation.

Now suppose two exits $y,z$ are in a component of boundary less
than eight. They have the same color $a$ on distinct mobile ports
$j,k$, with neither mate colored $a$. Thus $y,z$ are nonadjacent.
By the boundary lemma, up to symmetry $y$ is a noncut vertex of
a low four-clique $F=\{y,w,v,d\}$, with the bridge at $d$. The
other end is either $z$ itself or the cut vertex of a second
four-clique containing $z$. Neither exit can be a cut vertex of
a four-clique since it has a high neighbor.

From the first visit, fill $x$ with $a$ and erase $y$ or $z$.
These two slides give colorings identical off $y,z$. In the first,
$Q$ vetoes $a$ at $y$ since putting it back would undo the repair
at $Q$. Hence $w,v,d$ have the three other colors. Write $b$ for
the color of $d$.

Slide from $y$ to $w$, or separately to $v$. Each of these lows
has exactly one high neighbor by the four vetoes. Its high clique
must veto $a$ when the blank arrives, since the other three
vertices of $F$ have the other three colors.

**At least one of $w,v$ has its high neighbor outside $Q$.**
To see this, the veto of $a$ at $y$ fixes $j$ to $a$ because
the mate of $y$ is not $a$. Moving the blank to $w$ preserves
this permutation. So if $w$ meets a different port of $Q$, a
veto of $a$ there must be a wall threat. That panel must omit
$j$, since $y$ now has the old color of $w$. But the mates of
$x$ and $z$, on two different ports other than $j$, both lacked
$a$ before the slide. The mate of $x$ lacked it because the
arrival port was initially fixed to $a$. At most one of the two
mates could be the new blank. This excludes the threat. The same
holds for $v$, and $j$ has room for only one contact besides $y$.

Say $w$ meets $R\ne Q$. Return to the second coloring, with $z$
blank and $y$ colored $a$. Slide along the shortest low path from
$z$ to $d$, then to $w$. When the blank reaches $w$ the other
three vertices of $F$ now lack $b$, so $R$ must veto $b$.

Compare $R$ just before the last slide on each route. Neither
$y$ nor $d$ meets $R$, so shifting their blanks to $w$ does not
affect the veto at $w$. If the bridge goes directly to $z$, the
two boards at $R$ can differ only at $z$, which has color $a$
in the first and $b$ in the second. The board with $z$ blank
is precisely the restriction of the second coloring before its
low slides. There $R$ must give a veto if it meets $z$. The
comparison lemma gives $a=b$, impossible. If the path goes via
a second cut vertex, both cut vertices have no high neighbors
and $z$ has just its neighbor in $Q$. The boards are identical
at $R$, giving the same contradiction.

## The count

Write $S$ for the union of reached components. At each reached
vertex $v$, exactly $4-d_L(v)$ neighbors are high. Thus the
number of contacts with $S$, counted over high cliques, is

$$\sum_{T\subseteq S} b(T),$$

where $T$ ranges over low components. Each clique with at most
four reachable contacts claims at least four units of boundary.
Each remaining clique has two exits and claims at least eight,
whether their components are different or the same. The claims
are disjoint and omit the component of an initial blank, worth
at least four. The displayed sum would therefore be at most
itself minus four.

There is no blank. Choose legal permutations independently on
the high cliques and restrict to $A$, contradicting its choice.
This proves the coloring theorem. In a 5-critical graph a $K_5$
exhausts the graph, proving the conjectured Ore conclusion in
this case. $\square$

## Verification

The two graph theorems are `fourCliqueCase` and `fourColor` in
`Reopen.Door.Clear.LowEdge`. The proof uses the following files.

* [LowSlide](../proofs/bk9-core/LowSlide.lean), [LowMark](../proofs/bk9-core/LowMark.lean) and [LowExit](../proofs/bk9-core/LowExit.lean) prove the slide, protection and separation lemmas.
* [LowCompare](../proofs/bk9-core/LowCompare.lean) and [LowLeaf](../proofs/bk9-core/LowLeaf.lean) prove the comparison and the two-entry contradiction.
* [LowCount](../proofs/bk9-core/LowCount.lean) gives the coloring theorem on networks under the boundary lemma.
* [LowBoundary](../proofs/bk9-core/LowBoundary.lean) and [LowShape](../proofs/bk9-core/LowShape.lean) prove the boundary lemma for Gallai forests.
* [ClearGraph](../proofs/bk9-core/ClearGraph.lean) and [LowGraph](../proofs/bk9-core/LowGraph.lean) handle the passage to and from finite simple graphs, including the critical-set reduction.

From `proofs/bk9-core` run `lake env bash verify-low.sh --replay`
with the pinned toolchain and Mathlib available. The
[script](../proofs/bk9-core/verify-low.sh) builds the local modules
in a fresh directory and replays the exported proofs with Lean,
Lean4Lean and Nanoda. It also checks the previous independent-low
coloring and repair theorems.
