# Four-cliques with at most six contacts

In [the sliding proof of Brooks](BLANK.md) we choose a color, leave
the blank's vertex with that color, and come back along an edge of
our choosing. What happens if each edge is replaced by a constraint
involving several vertices?

**Theorem.** Take disjoint four-cliques and an independent set of
vertices called lows. Each low has at most four neighbors, in distinct
cliques. Each vertex of a clique (a *port*) has at most two low
neighbors. If at most six edges go from each clique to the lows, the
graph is 4-colorable.

There is no bound on the number of cliques. In particular, in any
uncolorable instance some clique must still have at least seven
contacts after restriction to a smallest uncolorable set of lows.
The fully occupied case in [Conjecture 12.1](HIGH_CLIQUES.md) has
**eight** contacts per clique. It remains open.

**List version.** Give each low $x$ a nonempty list $L(x)$ of the
four colors with $|L(x)|\ge d(x)$. Join two lows when they meet a
common clique. If each component of this auxiliary graph has at most
one low with a list of size less than three, the coloring can respect
all the lists. The highs still have all four colors.

This version lets us [precolor whole cliques](#6-precoloring-cliques)
with seven or eight contacts, even in some fully occupied examples.

## 1. Color the lows first

Think of a low as a row, and of a clique $q$ as one constraint on
its incident rows. At each port the list of available colors is the
complement of the colors on its rows. The lists have size at least
two. We need four distinct representatives, independently in each
clique. By Hall's theorem only two things can go wrong.

* **A.** All four ports see some common color on their rows. This
  leaves at most three colors in the union of the four lists.
* **B.** Three ports each see the same pair of distinct colors. The
  union of the corresponding three lists has size two.

Under the six-contact bound A requires occupancies $1111,2111$ or
$2211$, up to order. In particular at least two ports are single.
B requires $2220$. All other constraints are automatic.

Suppose the theorem fails. Retain a smallest set of rows for which
the problem is insoluble, keeping all cliques. Recompute occupancies
on these rows. We have at least one row. A coloring with one row $x$
blank is *live* if every occupied row respects its list and each
clique can be satisfied by some choice for $x$ from the full four
colors. These test choices need not agree or belong to $L(x)$.
A live coloring exists at every $x$ by minimality. Indeed, after deleting $x$ and coloring the graph, in
each incident clique we can avoid the color at the port of $x$.

Each incident clique now vetoes at most one color for $x$. Just fix
one legal coloring of that clique ignoring $x$. Any color different
from the color at its port works. Since we cannot finish, the row has
exactly $|L(x)|$ incident cliques, each vetoing a different member
of $L(x)$. Indeed, together their vetoes must cover $L(x)$. Thus
we may discard all cliques with no rows, and all remaining cliques
are of type A or B.

## 2. A move

Fill $x$ with the color vetoed by $q$, which is in its list. Now $q$
alone fails. Erase a different row $y$ of $q$ whose color can be
changed to repair $q$ using the full palette.
The new position is live. Every other clique can use the old color
of $y$, even if it also meets $x$. **At the new blank, $q$ vetoes
the old color of $y$.**

Draw directed arcs for the following moves, independent of the colors.

* In A draw arcs from each row to every other row on a single port.
  Indeed all the single rows have the common color in a failure.
  Changing any one of them breaks the failure since another single
  remains. Also the color just put at $x$ must be that common color,
  even for a double port. Otherwise the failure already held without
  $x$, contrary to liveness.
* In B draw arcs both ways between the two rows at each port. In a
  failure, changing **any** row to a different color breaks the equality
  of the three pairs. We keep moves between ports in reserve.

Take a sink strongly connected component $S$ of the arcs. Every
ordinary move from $S$ stays in $S$.

## 3. Which rows can be in the sink together?

**Separation lemma.** Let $X,Y$ be disjoint sets of rows of $q$.
Suppose we can move through $q$ from any $x\in X$ to any $y\in Y$,
possibly by a reserve move. Suppose ordinary $q$-moves from $Y$ stay
in $Y$. Finally suppose in live positions with $x$ blank, the colors
on $(X\cup Y)-\{x,y\}$ determine the color at $y$. Then $S$ cannot
meet both sets.

*Proof.* Otherwise take a shortest directed path in $S$ from $Y$ to
$X$, say from $y$ to $x$. Its interior misses both sets. Start with
$x$ blank, move through $q$ to $y$, and follow this path back. The
first arc of the path uses a different clique, so it gives $y$ a color
different from the one just vetoed by $q$, namely its old color.
No other row of $(X\cup Y)-\{x\}$ changes. This contradicts
determination. □

For A, take $X$ to be one row on a double port and $Y$ all the single
rows. With $x$ blank the single rows agree, so any other single
determines $y$. If $x$ were in $S$, its arcs would put $Y$ there too.
Thus only single rows of A can lie in $S$.

For B, take $X$ to be one port pair and $Y$ the other two pairs.
For $x\in X$ blank and $y\in Y$, fill the blank with the vetoed color.
The intact third pair tells us the common two colors. The mate of
$y$ tells us which of them $y$ must have. Thus at most one port pair
of B meets $S$.

## 4. Come back with a prescribed color

All arcs within $S$ are now reversible. Take a leaf $x$ of a spanning
tree of this connected undirected graph, choosing a leaf with at
least three listed colors. Such a leaf exists. Each row has at least
one incident clique, each of which supplies a move, so the tree has
at least two vertices. At most one vertex of $S$ has a short list.
Deleting our leaf leaves $S-x$ connected.
Start with $x$ blank and fix a clique $q$ there.

We can make $q$ veto **any prescribed color** $t$ in $L(x)$ at $x$. Depart
through the clique vetoing $t$, putting $t$ at $x$. Walk in $S-x$
until we first reach a row with a $q$-arc to $x$. Return along this
arc. By the move rule $q$ now vetoes $t$ at $x$. No row outside $S$
has changed, and at most one row with a $q$-arc to $x$ has changed.

* In A with at least three singles, at least two other single rows
  copy the veto at $x$. At least one is untouched. Choose $t$
  different from the original veto.
* In A with two singles, both rows on a double port lie outside $S$.
  In B, both rows on another occupied port lie outside $S$. In either
  case the veto always belongs to the colors of those two rows.
  Choose $t$ outside that set.

Both choices are impossible. □

## 5. Where seven changes the proof

At $2221$ the same clique can fail in either way. For example, put
$(0,1),(0,1),(0,1),(2)$ on its ports. Erasing the first zero and
replacing it with 3 repairs the failure. Erasing the single row
instead cannot help at all. Conversely with $(0,1),(0,2),(0,3),(0)$,
changing the single row to 1 repairs the failure, while changing the
first 1 cannot help. So the available moves can depend on the colors,
even with the same starting blank at the first zero. In $2222$ there
is no single row. Extending the argument requires control of the
moves that remain available during a return.

## 6. Precoloring cliques

Start again with all four colors and allow up to eight contacts.
Properly color any collection $P$ of cliques, independently. Set aside
every low that already sees a repeat among its colored neighbors.
It can be colored last, regardless of the remaining choices, since
it will see at most three colors. Call the remaining lows active.

**Extension test.** The precoloring extends if

1. every uncolored clique has at most six active contacts,
2. no active low sees all four colors, and
3. among active lows joined by sharing an uncolored clique, each
   connected component has at most one low seeing two or more colors
   already.

Indeed delete the precolored cliques and the rows set aside. Each
remaining low loses at most one color per deleted neighbor. Its new
list therefore has size at least its remaining degree, and the
hypotheses are precisely those of the list version above.

**In particular,** if no low meets two of the seven- or eight-contact
cliques, *any* coloring of all those cliques extends. The same holds
if just one low meets two or three of them and every other low meets
at most one. One exceptional row per remaining component is enough.

**A cycle obstruction.** In the bipartite incidence graph of the
seven- and eight-contact cliques and their lows, suppose deleting
at most one low leaves a forest. Root each nontrivial tree at a
clique. When a low has a parent clique and child cliques, give the
port it reads in each child the color it sees in its parent. Complete
each child's permutation arbitrarily. Every low of the forest with
at least two incidences now sees a repeat. The exceptional low could
still see all four colors if it has four incidences. Thus the forest
case always works, and the one-deletion case works if the deleted
low has at most three incidences. This also covers every graph with
only one cycle in that incidence graph. To see this, choose a low
on the cycle. If it has four incidences, at least one of its other
incident edges is a bridge. Permute all colors in that branch to
give the low a repeat without disturbing any other agreements.

**Examples with all ports used twice.** For $m\ge3$ take cliques
$P_i,Q_i$ with subscripts modulo $m$. For each $i$ and $a=0,1$ take
two lows with the following four neighbors, where the second entry
of each pair names the port.

| Low | First | Second | Third | Fourth |
| --- | --- | --- | --- | --- |
| $A_{i,a}$ | $(P_i,a)$ | $(P_{i+1},a)$ | $(P_{i+2},2)$ | $(Q_i,3)$ |
| $B_{i,a}$ | $(P_i,3)$ | $(Q_i,a)$ | $(Q_{i+1},1-a)$ | $(Q_{i+2},2)$ |

Every port is used twice. Precolor $P_i$ by port number. All the
$A$ rows see a repeat, leaving six active contacts at each $Q$
and a three-color list at each $B$. The test still works with any
rewiring of the $B$ contacts on the $Q$ side that keeps distinct
cliques per row and two uses per port. It imposes no condition on
the size or cycle structure of that residual graph.

[precolor.py](../research/blockers/precolor.py) checks the test on these
examples. The extension test is sufficient. It does not produce a suitable
$P$ for an arbitrary saturated instance.

## 7. What is formalized

[SixRules.lean](../proofs/bk9-core/SixRules.lean) starts with forbidden
assignments and local hypotheses (`Rules`, `Star`, `Pair`).
`Rules.no_critical` rules out every finite nonempty such system
admitting a live position at each row and no solution, under the
list-size and separation hypotheses.
`SparseShort` only checks components of reversible moves, a subgraph
of the auxiliary graph in the statement. The proof derives
the veto and movement rules in §§1–2.
[SixDoors.lean](../proofs/bk9-core/SixDoors.lean) proves separation
(`separate`), the two alternatives (`local_rule`), the prescribed
return (`route`) and the contradiction (`impossible`). The proof uses
`Blank.pivot` from [Slides.lean](../proofs/bk9-core/Slides.lean).

The graph reduction by minimality, Hall's theorem and the verification
of the local hypotheses for the port patterns are on paper, as are
the applications of the list version in §6.
[six_doors.py](../research/blockers/six_doors.py) independently checks
the local calculations by trying permutations of the four colors.
It covers all 11,173 assignments over the 13 sorted shapes of total
size at most six. The numbers of forbidden assignments for $1111$,
$2111$, $2211$ and $2220$ are respectively 4, 28, 196 and 48.
See [replay instructions](BLANK.md#checks).
