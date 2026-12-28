# The third component must have a leaf

**Proposition (paper proof).** In a least counterexample with three
low components $D,E,F$, suppose $E,F$ offer mixed triples. Then $D$
has a leaf seeing a whole high triangle.

We use [the two-repetition argument](THREE_PINS.md), including its
notation. The additional reasoning here, in particular the treatment
of identical neighbor sets, has not been checked in Lean.

Suppose otherwise. By the previous proposition $D$ has a cut vertex
and by [the three-offer argument](THREE_OFFERS.md) it offers nothing.
Hence there is no leaf in $D$. Take two end blocks. Both contain
cycles, so the total cycle rank $c$ and high-clique cost $\delta$ satisfy

$$c\ge2,\qquad \delta+2c\le10,\qquad \delta\le6.$$

In particular if two different high cliques of orders two or three
occur, they are both triangles, and $E,F$ are trees. Each high
triangle can support at most one pure leaf by
[the common-neighbor test](MIXED_LEAF.md).

Choose a mixed triple in each of $E,F$. By a link we mean a pair
in different cliques in a triple on which we require equal colors.
Use distinct colors for disjoint links. If the links meet, all their
vertices must lie in different cliques and we use one color on them.
Call the endpoints pins. Any completion blocks $D$. We may make
these choices anew throughout.

## What two triples can force

We record two consequences of the cases in [the preceding proof](THREE_PINS.md).

1. If **four specified positions** are always pinned, the triples
   have the form $\{a,b,x\},\{a,b,y\}$ with $a,b$ in one clique and
   $x,y$ in another. Their union is the four specified positions.
   Both alignments are possible, so no two distinct positions are
   forced equal.
2. At most **one pair** of different positions can be forced equal
   in every coloring repeating on both triples. If there is such a
   pair $v,w$, some triple contains both. The two cliques of $v,w$
   contain both triples and one is a triangle.

Here are details for the second assertion. Only positions in a common
link or linked through its shared endpoint can be forced equal by a
particular choice of links. An unpinned position has at least two
options in its clique. If there is a common mixed pair, use that pair
alone. To force it, the remaining two positions, one in each triple,
must both be in the clique of the same end of the pair. Otherwise
use disjoint links, one to each end. Those two positions are distinct
since identical triples allow another choice of pair. This gives a
triangle by single contact. Two common positions in the same clique
allow both opposite alignments. Disjoint triples allow independent
variation.

For just one shared position $u$, if neither triple can link away
from $u$, the two doubles are in different cliques and can be varied
independently. Otherwise write the triples as $\{u,v,w\},\{u,p,q\}$
with $v,w$ in different cliques. Use $vw$ and vary the other link.
Only $v=w$ in color could be forced. If $p,q$ are in different
cliques, use $pq$ and vary the first link. Otherwise a link from $u$
to either $v$ or $w$ can be combined with a link from $u$ to $p$
unless its target lies in the clique of $p,q$. Thus, up to order,
$v,p,q$ lie in one triangle and $u,w$ lie together. This proves 2.

## Reading an end block

By [the block decomposition of a failure](CONJECTURE_12_1.md) and
Brooks, an end block is a complete graph or an odd cycle. Its cut
vertex has a neighbor outside the block, so its internal degree in
the block is at most three. The noncut vertices all have identical
residual lists in every failure. **Any high seeing some but not all
of these noncut vertices is pinned.** The proof of the
[local lemma](THREE_PINS.md) uses just equality of those lists and
the absence of repetitions there.

In a four-clique end block the three noncut vertices each see one
high. They cannot all see the same one by the common-neighbor test.
Thus they force a pair to agree. In a cycle end block each noncut
vertex sees two highs. If two neighbor sets intersect in just one
position, the other two must agree in color.

If two neighbor sets are disjoint, their four positions are always
pinned. By 1 both alignments are possible, so the sets must be the
two within-clique pairs. Both cliques must therefore be small, hence
triangles, with $E,F$ trees. As in the preceding proof, fixing one
triple forces the other one uniquely since the union must be the
same four positions. In particular neither component is a singleton.
The shared double has already used one contact per member in $D$,
and one on each of the two chosen mixed leaves. This leaves at most
one pure leaf on the other triangle, too few for two trees.

The only remaining alternative to a forced equality is that all
noncut vertices in the cycle see the same pair $x,y$. There are
only two such vertices by the three-contact bound. Call them $a,b$
and the cut vertex $t$. Neither $x$ nor $y$ has another contact in
$D$. A third would have to be $t$ by the
[triangle lemma](../proofs/bk9-core/AgreementDirect.lean), and the
other high would violate [Fan.once](../proofs/bk9-core/AgreementFan.lean)
by seeing both $a,b$.

## When the pair is identical

**Each of $x,y$ in a clique of order less than four is always
pinned.** Otherwise change it to an unused color of its clique.
If the two high colors agree, we are done by the repetition at $a$.
When they differ, remove $a,b$ and restrict the list at $t$ to the
two colors of $x,y$, intersected with its old list. This is exact
since $a,b$ must use the other two colors. Let $d$ be the number of remaining low neighbors
of $t$. In each failure its reduced list has size at least $d$,
since at most $2-d$ further high neighbors can forbid colors.
All the other lists are unchanged. Color the rest of the component
except $t$ greedily toward $t$. Its $d$ neighbors must use every
color in each of the two reduced lists, so both lists equal their
color set. But the two original pairs differ by one color. If
$d=2$ they survive intact, and if $d=1$ the single further high
neighbor must forbid a color common to the two pairs, leaving
different singletons. Both are impossible.

We give the details excluding a member $y$ of a four-clique $Y$.
It has spent both contacts in $D$. Every choice of links must put
$x$ in the same color class as some position of $Y$ used by the links.
Otherwise give $y$ the color of $x$, choosing a fresh color for both
if $x$ is free. Here $x$ is outside $Y$ by single contact.

Call a link joining $x$ to $Y$ forbidden for this paragraph.
Each triple has a nonforbidden link since it meets $Y$ at most once.
Disjoint triples allow such links independently. If just $u$ is
shared and a nonforbidden link avoids $u$, do the same. Otherwise
inspect the two positions besides $u$ in each triple.

* If both pairs are doubles, they lie in different cliques. If $u=x$
  neither double is in $Y$. Otherwise choose a member other than
  $x$ from each double.
* If a pair is mixed it consists of $x$ and a position of $Y$.
  The other pair must be a double outside $Y$ and cannot contain $x$.
  Link $u$ to the position of $Y$ and to one member of the double.

In the latter case $u$ is outside $Y$ by single contact. All these
choices avoid putting $x$ together with a position of $Y$.

A shared mixed pair suffices unless it is $x,z$ with $z\in Y$.
If so, both third positions lie outside $Y$. If one is outside the
clique of $x$, link it to $x$ and the other to $z$ (if identical,
just use the common nonforbidden link). Otherwise $x$ and the two
different third positions form a triangle. But $x$ already sees
$a,b$ and a vertex in each of $E,F$, too many contacts.

Finally, for a shared double use either opposite alignment. The
only way both put $x$ with a member of $Y$ is that $x$ is in the
double and both singletons lie in $Y$. The double must be a high
pair since $x$ needs four contacts. With cost four there is no
other small clique and $c\le3$. Every choice of triples must have
this form, so every mixed triple contains that same high pair.
An isolated low cannot meet that requirement. At least one of
$E,F$ is a tree and all its leaves are mixed. This would use more
than the four contacts of $x$.

Thus both positions of an identical pair are small and always pinned.

## Putting the ends together

An end with an identical pair uses two pins that have no other
contact in $D$. The other end would require at least two more.
Four mandatory pins preclude a forced equality by 1. So both ends
would have identical pairs. All four pins would have to be in small
cliques, necessarily two triangles, yet the shared double would
need at least four contacts per member. This excludes identical pairs.

Both ends now force an equality, necessarily the same one $v=w$
in color by 2. Each of $v,w$ has at least two contacts in $D$.
One of their cliques is a triangle and the other has odd order by
parity and the budget of six. There are no further small cliques.
Thus $E,F$ are trees. Neither triangle, if present, can support a
pure leaf since its member in the forced pair already spends two
contacts in $D$ and at least one on a mixed triple.

Take $v$ in the triangle. It has just one contact left outside $D$,
say in $E$. For every choice of triples, one must contain both $v,w$
by 2, so every mixed triple of $E$ contains both. This excludes an
isolated low, since among four mixed neighbors a mixed triple can
omit at least one of any two specified positions. The two or more
leaves of $E$ now both require $v$, a contradiction. $\square$
