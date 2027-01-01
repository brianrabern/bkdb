# What can we delete throughout the shuffle?

[The cut count](SMALL_CUTS.md) · [The two-edge reduction](THREE_ENDS.md) · [The v3 shuffle](SHUFFLE_TALK.md)

Suppose the shuffle replaces $x$ by $w$ on a side $S+x$. Which
vertices can we erase from $S$ and still know that the surviving
neighbours of $w$ lie in one component?

**We can erase a whole fixed four-clique.** For a fixed edge the
answer is more interesting. If erasing its endpoints separates the
surviving neighbours, then at some reachable departure those very
endpoints each supply one edge of a two-edge cut in the critical
witness with the departing vertex deleted.

Here fixed means present and nonreleasable in the v3 sink. The
second assertion allows the witness and the departing vertex to
change. Both assertions concern actual moves in the sink.

## The short proof for a four-clique

Let $J$ be 5-critical with maximum degree at most five. Call a
vertex of degree four low. Suppose $D$ is a four-clique of lows.
Each vertex of $D$ has one neighbour outside. In every 4-colouring
of $H=J-D$ these four neighbours have the same colour. Otherwise
we can colour the clique from the four lists of size three by Hall.

Thus $H$ is connected. Every component touches $D$, and we may
permute its colours independently. Suppose $H-x$ splits into two
nonempty parts $A,B$ with no edges between them. Both touch $D$
since $J-x$ is connected. Say $x$ has at most two neighbours in $A$.

**A contact in $A$ can take any of the three colours other than
the colour of $x$.** Indeed, send the contact's colour to the
desired colour. Of the colours missing on the neighbours of $x$
in $A$, choose a different source colour to send to the colour of
$x$. Complete the permutation and apply it just in $A$.

Now we can disagree with a contact in $B$, a contradiction.
So $H$ stays connected after any single vertex deletion.

## What a separation costs

More generally let $D$ induce a connected graph of lows on at
least two vertices that remains connected on deleting any one
vertex. This includes an edge. We do not require maximality.
Again $H=J-D$ is [connected](LowComplement.lean). Suppose $x$
separates $H$ into $A,B$ as above, with $d_A(x)\le 2$.

**Claim.** At each $u\in D$, put $r=d_H(u)$. Then

$$
2\le r,\qquad d_D(x)+2+r\le d_J(x).
$$

**Proof.** Colour $H$ with four colours. For each $u\in D$ write
down the colours of its neighbours in $H$ in a row. All rows
contain the same colours, each just once.

To see this, the available list at $u$ has size at least $d_D(u)$.
Any surplus lets us colour greedily towards that vertex, so there
is no repetition. If adjacent vertices have different available
lists, colour one with a colour unavailable at the other. Deleting
the first leaves a connected graph with a surplus at the second.
Again we can finish. See [the common list lemma](../bk9-core/Proof/CriticalLists.lean).

Write $p$ for the colour of $x$. As before, both sides touch $D$.

1. **Every contact in $B$ has colour $p$.** Otherwise let its
   colour be $j$. It must occur in every row however we permute
   $A$ legally. Take a row meeting $A$. If $j$ occurs outside $A$
   in this row, send a colour occurring in its $A$ part to $j$.
   This repeats $j$. Otherwise send a colour missing from its $A$
   part to $j$. Such a colour exists since the row has at most
   three entries. Now $j$ disappears. Both permutations are legal
   by the observation in the short proof.
2. **The $A$ parts of all rows agree.** Send any colour occurring
   in one of them to a colour different from $p$. Every row must
   display the new colour in $A$, so undo the permutation. In
   particular $p$ never occurs in an $A$ part, since it would
   repeat in a row touching $B$. Thus every row has exactly one
   entry from $B\cup\{x\}$ and at least one from $A$.
3. **Each colour on the $A$ part occurs on an $A$ neighbour of
   $x$.** Otherwise interchange it with $p$ just in $A$. This
   puts $p$ in an $A$ part, which we have ruled out for every
   colouring. Hence $r-1\le d_A(x)$.
4. **The other side costs at least three neighbours of $x$.**
   If $d_B(x)\le 2$, reverse the sides in step 1. This puts
   $p$ on all the contacts in $A$.

Adding the three contributions at $x$ gives the claim. $\square$

See [renaming](BlockPivot.lean), [the row argument](BlockBudget.lean)
and [the inequality](BlockSeparation.lean).

For a four-clique $r=1$, impossible. For a cycle $r=2$, so $x$
can see at most one vertex of the cycle. For an edge $r=3$, so
$x$ has degree five, misses both endpoints and splits its neighbours
two against three. By step 2 each endpoint has one edge to $B$.
Those two edges are the entire cut between $A\cup D$ and $B$ in
$J-x$.

Consequently **deleting both ends of any low edge preserves
two-connectivity in a least counterexample to Conjecture 12.1**.
Indeed the [two-edge reduction](DeletionCut.lean) would give a
counterexample with at least four fewer vertices. See
[split_edge and edge_complement](BlockEdge.lean).

This last conclusion needs a hypothesis. Take two nonadjacent tips
$x,z$ complete to a triangle. Add a disjoint four-clique and join
two of its vertices to $x$ and the other two to $z$. This is the
nine-vertex Ore graph. Delete the two clique vertices joined to $z$.
Now $x$ is a cutvertex. This example concerns critical graphs alone.

## Back to the shuffle

Erase the same fixed set $D$ of at most four vertices all round a
return walk. Each exchanged vertex has five neighbours on the
continuing side before erasure, so at least one survives. If the
surviving neighbours of each departing vertex lie in one component,
removing it preserves the number of components. Insertion can only
decrease that number. Since we return, insertion never joins two
components. This is the zero-edge case of the
[cut count](SmallCutWalk.lean) suggested by Wang's
[cycle-rank argument](https://doi.org/10.5281/zenodo.25858837).

All five side neighbours of a departing vertex lie in its critical
witness $J$. Fixed vertices in the witness are low, and all their
edges to other witness vertices are present in $J$.

* A fixed four-clique meeting $J$ is [wholly in it](FixedFour.lean).
  Apply the short proof, or just use connectivity of $J-x$ if the
  clique misses $J$. This proves [together_off_four](SinkBlockCut.lean).
* If deleting a fixed pair of adjacent vertices separates incoming
  neighbours, at some step the departing neighbours must also be
  separated after the deletion. Both vertices belong to that
  witness, since [a single fixed vertex cannot do this](SinkFixedCut.lean).
  Apply the edge case to that witness. This proves
  [reachable_cut](SinkEdgeCut.lean).

The cut is in the witness. There may be other paths on the whole
side. More importantly, a witness in a BK sink need not be a least
counterexample to Conjecture 12.1. Applying the smaller-graph
reduction to it does not by itself give a new position of the
shuffle. We still need a way to choose a useful departure.
