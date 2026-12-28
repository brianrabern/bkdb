# Three low components cannot all offer triples

**Proposition.** If a least counterexample to [Conjecture 12.1](CONJECTURE_12_1.md)
has exactly three low components, at least one has no vertex with
three or more high neighbors in more than one high clique.

This is a paper deduction. The simultaneous coloring argument through
the restriction to two cliques is [checked in Lean](../proofs/bk9-core/AgreementMarriage.lean).
The counts and case assembly below have not been formalized.

## Leave one component out

Suppose each of the three components offers a mixed triple. By
[the simultaneous Brooks argument](DISTINCT_CLIQUES.md), every pair
of high neighbors of a low in different high cliques lies in the
same two cliques $Q,Y$. This includes pairs at internal vertices.
We always mean entire components of the high graph by high cliques.

For **any** one low component $D$, color $Q,Y$ so that each of the
other two has a repetition on a mixed triple. This is possible by
giving the two triples different owners. Now $D$ must be blocked
however we color the remaining high cliques, since a repetition
allows greedy coloring towards its vertex.

**There is no isolated low.** Its four high neighbors would lie
in $Q,Y$ and meet both. If both cliques have order at most three,
use the same three colors on them, padding to three positions apiece.
The isolated low is automatic. Each of two chosen mixed triples
elsewhere fails to repeat in just a third of the six alignments of
the positions. Its singleton must align with the position missed by
its double. Some alignment therefore solves all three.

If $Y$ has order four, the isolated low must see all of a triangle
$Q$ and one vertex of $Y$, by single contact. Each of the other two
chosen triples uses two members of $Q$ and one of $Y$. Color $Q$.
The three demands on vertices of $Y$ give lists of sizes $3,2,2$
within these three colors. Intersect lists at identical vertices.
With three different vertices choose distinct colors for the two
shorter lists first. With two vertices the lists have sizes at least
$1,3$ or $2,2$. With one vertex the intersection is nonempty.
In every case complete the injection on $Y$. This solves all three.

Thus each component has a mixed leaf, where a leaf has low degree one.

## Where can the other cliques go?

Write $h,\ell$ for the numbers of highs and lows, $c$ for the total
cycle rank of the low graph and $\delta=\sum_M |M|(4-|M|)$ over the
high cliques. By [counting the contacts and using density](MIXED_LEAF.md),

$$2h+\delta=2\ell+6-2c,\qquad \ell-h\le2,\qquad \delta+2c\le10.$$

Also $h$ is even. At least one of $Q,Y$ has order less than four,
since a mixed leaf sees two vertices in the same clique. Thus
$\delta\ge4$ (an odd order requires another odd order) and $c\le3$.

Let $M$ be a high clique other than $Q,Y$. Every low seeing $M$
has all its high neighbors there. Each $u\in M$ has **at most two**
contacts in each low component. Otherwise
[Least.twoMates](../proofs/bk9-core/AgreementForkSide.lean)
gives two highs in different cliques, each sharing a low neighbor
with $u$. Both would have to lie in $M$.

If $|M|<4$, no $u\in M$ has exactly one contact in any $D$.
Leave $D$ out as above and change $u$ to an unused color of $M$.
Both assignments would block $D$, contrary to the
[single-contact lemma](../proofs/bk9-core/AgreementSignal.lean).
As $u$ has $6-|M|$ low neighbors in total, $|M|$ is even.

Consequently all leaves see only $Q,Y$. A leaf with all its high
neighbors in one clique needs a triangle. A clique of order $s$
supplies $s(6-s)\le9$ contacts, so there are at most six leaves.
Summing internal degrees $d$ in the low graph now gives

$$\sum_{d(v)\ge3}(d(v)-2)=\#\text{leaves}-6+2c\le6.$$

This excludes $|M|=4$. Its eight contacts would go to eight distinct
lows of internal degree three, by single contact and the absence of
mixed pairs involving $M$.

**Suppose there is an extra pair $M$.** It contributes four to
$\delta$. The orders of $Q,Y$ have the same parity, so the only
possibilities within the remaining budget of six are $(2,4),(1,3)$
and $(3,3)$. Two singletons cannot supply a triple.

* For $(2,4)$ we have $c\le1$. At least two components are trees,
  so there are at least five leaves. Each needs both members of the
  pair $Q$, which have only four low neighbors apiece.
* In the other two cases $\delta=10$, so there are three trees.
  They need at least six leaves and thus eighteen contacts from
  $Q,Y$. This forces $(3,3)$ and exactly six leaves. All three
  trees are paths and the leaves exhaust the contacts of $Q,Y$.

In this last situation choose a path meeting $M$, and solve the
other two components on $Q,Y$. Start at an end of this path next
to an interior vertex. The end has a unique available color, since
two would already allow extension. The interior vertex sees both
members of $M$ (there is only one extra pair). Give one member that
unique color. After coloring the end, the interior vertex has lost
at most two colors from its list of four but has just one remaining
path neighbor. Greedy coloring toward it finishes the path.

## Only two high cliques

Again by parity and single contact the possible orders are
$(2,2),(1,3),(2,4),(3,3)$. For $(2,2)$ put the same two colors on
both cliques. Every mixed leaf has a repetition. For $(1,3)$ we have
$\ell\le6$, so the three components are edges and need eighteen
contacts, whereas the cliques supply fourteen.

For $(2,4)$ and $(3,3)$ we have $\ell\le8$. A component containing
both a cycle and a leaf needs at least four vertices. The other two
need at least two each. Equality would force a triangle with a
pendant edge and two separate edges, so $c=1$. But then
$\ell=h+\delta/2-3+c\le7$. Thus all three components are trees.
For $(2,4)$ there are at most four leaves, as before. For $(3,3)$
we have $\ell=6$, leaving three edges on two high triangles.
[Theorem 1 on triangle contacts](TRIANGLE_PORTS.md) colors this
graph. This is the last contradiction. $\square$

Together with [the fourth-place argument](MIXED_LEAF.md), this
leaves one or two components offering mixed triples if there are
exactly three components. A component with no such triple may still
have mixed pairs, or be colorable without any repeated high colors.

If two offer triples, the third [has a cut vertex](THREE_PINS.md)
and [a leaf seeing a whole high triangle](THREE_ENDS.md).
