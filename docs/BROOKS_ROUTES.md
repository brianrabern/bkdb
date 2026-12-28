# Landon Rabern's proofs of Brooks, and the moving blank

The method closest to [our sliding proof](BLANK.md) turned up in the
distributed algorithms literature. The closest connection to Landon's
work on BK is the partition proof in his dissertation. These are two
different connections. The distinction led to a [repair lemma](CHASE.md)
and a [list version of the six-contact argument](SIX_DOORS.md).

## What is already known about moving the blank?

* In [Srinivasan's 1992 Cornell report](https://hdl.handle.net/1813/6188),
  §2, Lemmas 4 and 5 (printed p. 4), a pebble marks the missing vertex.
  Traveling around a chordless cycle forces alternation. A second,
  overlapping cycle gives a way to disrupt it unless the union is a
  clique. This is a close mathematical precedent for our circuit and
  return. Some pages of the Cornell scan, including p. 3, are missing.
* [Panconesi and Srinivasan (1995)](https://doi.org/10.1007/BF01200759)
  already state an augmenting path of length $O(\log_\Delta n)$ for a
  proper ordinary coloring missing one vertex. This is stronger in
  length than the first $2n+2$ estimate in our puzzle. The publisher's
  abstract gives the bound. We did not check the full paywalled proof.
* [Ghaffari, Hirvonen, Kuhn and Maus](https://arxiv.org/pdf/1803.03248#page=15),
  §2.4, use precisely the same single step. In their proof of Theorem 5
  they move to a vertex of low degree or to a degree-choosable region,
  erase that region and color it afresh. Their Lemma 17 supplies the
  growth estimate in [our local argument](CHASE.md#short-paths).
* For edge-dependent color names, compare the shifting operation before
  Proposition 11 of [On DP-coloring of digraphs](https://onlinelibrary.wiley.com/doi/full/10.1002/jgt.22535).
  Our path lemma assumes a proper target exists. It does not classify
  uncolorable covers.
* [Kostochka and Nakprasit, Theorem 2, as stated by Bernshteyn and
  Conley](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/equitable-colourings-of-borel-graphs/D89E627F6AD71F5652DA3C8C61BB6A27)
  keep the size of every color class from decreasing. Bernshteyn and
  Conley's own Theorem 1.14 extends this to degree lists on connected
  graphs other than Gallai trees. Their Lemma 4.1 also moves a missing
  vertex. Compare [Catlin's theorem](https://www.sciencedirect.com/science/article/pii/0095895679900662)
  and [Sivaraman's proof](https://arxiv.org/pdf/1402.6298), which uses
  maximum independent sets and induction.

So the moving blank, overlapping circuits, logarithmic locality and
domination all have precedents. Our question asks about **each**
inclusion-minimal change set and **its specified final coloring**.
The short proof is to follow that coloring. We have no priority claim
for this formulation. Even arbitrary initial labels in the puzzle
require little extra work, as explained in [the path note](CHASE.md).

## Seven proofs and two more routes through lists

Numbers refer to Cranston and Rabern, [*Brooks' Theorem and Beyond*](https://arxiv.org/pdf/1403.0479).
The survey gives proofs by several authors. Here is what each one
arranges before trying to finish the coloring.

| Proof | What makes a color available | Relation to the current problem |
| --- | --- | --- |
| [1, §1](https://arxiv.org/pdf/1403.0479#page=3) | Give two nonadjacent neighbors of a last vertex the same color and keep the rest connected. | [Spare](SPARE.md) asks when many such agreements can coexist. |
| [2, §2](https://arxiv.org/pdf/1403.0479#page=4) | If Kempe exchanges fail, the two-color components from a blank are paths whose intersections are severely restricted. | Like sliding, it studies what is forced after every legal change. The objects moved are whole two-color components. |
| [3, §3](https://arxiv.org/pdf/1403.0479#page=6) | Hit the large cliques to reduce the degree. In the cubic case force distinct colors outside an induced cycle. | A variation after the proof dispenses with the cubic reduction. See the versions below. |
| [4, §4](https://arxiv.org/pdf/1403.0479#page=7) | Tverberg removes independent vertices while avoiding exceptional components built from cliques or odd cycles joined by bridges. | Controls the shape of what remains after taking a color class. |
| [5, §5](https://arxiv.org/pdf/1403.0479#page=8) | Minimize a weighted sum of internal edges, then the number of obstructions. Shorten a maximal path through different components or force a clique. | The closest ancestor of the BK partition method. The chosen path is measured in components. |
| [6, §6](https://arxiv.org/pdf/1403.0479#page=12) | Use a spanning tree with independent leaves, then Stiebitz's extension lemma. | A tree controls where extension is possible. Our use of a tree is only to choose a vertex whose deletion preserves connectivity. |
| [7, §7](https://arxiv.org/pdf/1403.0479#page=16) | A large independent set supplies enough crossing edges for a kernel-perfect orientation on a reducible piece. | This lifts an independence bound to list coloring. The survey points out the dependence of short proofs of that bound on Brooks. |

In [§8](https://arxiv.org/pdf/1403.0479#page=17), Theorem 11 gives
two proofs of the degree-list characterization. One finishes on an
even cycle with at most one chord, by Rubin's block lemma. The authors
also discuss the Alon–Tarsi proof. The other, after Kostochka, Stiebitz
and Wirth, forces equal lists and regularity and counts the ends after
deleting a vertex. Our local path theorem uses this characterization.
It therefore gives a refinement of repair, and would be circular as
an independent proof of Brooks. The original two [blank proofs](BLANK.md)
are independent of it.

## The versions on Landon's site

This inventory covers the Brooks-named PDFs in the public
[site archive](https://github.com/landon/landon.github.io/tree/master/graphdata/Papers),
the relevant dissertation chapters, the unfinished book and the survey.
It does not purport to cover private notes or every proof implicit in
stronger results.

* [brooks.pdf](https://landon.github.io/graphdata/Papers/brooks.pdf)
  uses endblocks to find the two starters of Proof 1.
  [brooks2.pdf](https://landon.github.io/graphdata/Papers/brooks2.pdf)
  completes a small separator by adding an edge and handles a clique
  minus an edge if the addition fails.
  [brooks3.pdf](https://landon.github.io/graphdata/Papers/brooks3.pdf)
  compares the equality patterns on a two-vertex cut. There is a small
  reversal in the draft. Read the first side as forcing equality and
  the second as forcing inequality. On the equality side each endpoint
  must see at least $\Delta-1$ neighbors there, or it can change color.
  Thus on the other side each sees only one neighbor, and the two
  endpoints have a common available color. This contradicts forced
  inequality. This correction concerns the one-page draft.
* [A different short proof](https://landon.github.io/graphdata/Papers/shortbrooks.pdf)
  maximizes a color class away from two nonadjacent neighbors. In
  degree three it compares several possible added edges when each
  produces a four-clique.
  [A similar shorter proof](https://landon.github.io/graphdata/Papers/shortbrooks2.pdf)
  excludes the diamond first, so one added edge suffices. Both still
  reduce to degree three. [The combined draft](https://landon.github.io/graphdata/Papers/shortbrooksboth.pdf)
  prints both, in the reverse order. The [list version](https://landon.github.io/graphdata/Papers/shortbrookswithlist.pdf)
  also gives the kernel argument.
* [Yet another proof](https://landon.github.io/graphdata/Papers/anotherbrooks.pdf)
  takes a maximal independent set at once. Induction leaves a clique
  or, in degree three, an odd cycle. Excluding a clique minus an edge
  permits the same added-edge argument at every degree. The
  [published proof and editors' note](https://kostochk.web.illinois.edu/math581/rabern.pdf)
  explain the connection to the referee of the survey. Compare
  [Basic Graph Coloring, Theorem 6](https://landon.github.io/notes/BasicGraphColoring.pdf#page=8)
  and the [Lean formalization](../proofs/bk9-core/BrooksLean/Brooks.lean).
* [A weird proof](https://landon.github.io/graphdata/Papers/brooks4.pdf)
  is the partition argument in [the dissertation](https://landon.github.io/graphdata/Papers/main_fancy.pdf#page=12),
  §3.1.1, and survey Proof 5. Chapter 2 of the dissertation gives the
  two cubic reductions. Section 4.2.2 gives the reduction again via
  the maximum-clique hitting lemma. Chapter 2 credits Reed's work on
  BK for the idea of adding edges in a smaller graph.
* [Kernel magic](https://landon.github.io/notes/BrooksKernels.pdf#page=3)
  (§2, also [archived here](https://landon.github.io/graphdata/Notes/BrooksKernels.pdf))
  uses the direct induction for ordinary coloring and lifts the
  independence bound to choosability. The online version additionally
  needs a patching argument.
* [An improvement](https://landon.github.io/graphdata/Papers/brooksimprovement.pdf)
  and the [February](https://landon.github.io/graphdata/Papers/brooks_beamer.pdf)
  and [October](https://landon.github.io/graphdata/Papers/brooks_beamer%202.pdf)
  talks develop stronger degree bounds. The October talk sketches the
  greedy tree proof. I count these as related sources.

One distinction matters for the four-clique question. In Proof 1
we *want* equal colors on two neighbors of the final vertex. In
Proof 3 we *want* different colors at two attachments of the final
clique. Both decisions create a spare choice. In the list version of
the [six-contact proof](SIX_DOORS.md), we can make some of those
decisions early and let the remaining rows carry the cost as shorter
lists.
