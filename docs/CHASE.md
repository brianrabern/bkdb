# A smallest repair is a path

Give each vertex $v$ of a finite simple graph a list of at least
$d(v)$ colors. Color all vertices but $x$ properly from their lists.
Suppose we can finish if we are allowed to change the colors in a
set $S$ containing $x$. Call such a set a *repair set*.

**Lemma.** If $S$ is inclusion-minimal, **every** proper completion
agreeing with the old coloring off $S$ can be obtained by sliding
along a simple path starting at $x$ with vertex set exactly $S$,
then filling the last blank. All intermediate colorings are proper
off the blank.

*Proof.* Pick the desired completion $g$. Put $g(x)$ at $x$.

If $S$ has more than one vertex, there was no free color at $x$.
So every color in its list occurred at exactly one neighbor. Erase
the unique neighbor $y$ that had $g(x)$, simultaneously with the
placement. It belongs to $S$, since $g(y)\ne g(x)$. This is a legal
slide. Now $S-\{x\}$ is a minimal repair set at $y$. Any smaller
repair there, together with $x$, would have worked at the start.
Continue by induction. For a singleton just use $g(x)$. □

Equivalently, follow a known solution while the blank is blocked.
Every vertex we leave agrees with the solution, so we can never slide
back to it. Stop at the first free color. Minimality is what lets us
prescribe the **entire** final coloring in the lemma.

The path need not be induced. Each prescribed target determines the
next vertex uniquely. Minimizing the number of changed old vertices
therefore gives exactly the minimum number of slides. Even with
nonnegative costs for disturbing individual vertices, some optimal
repair has this form. Take an inclusion-minimal subset of an optimal
repair set.

The proof also works if an edge matches colors at one end to colors
at the other and forbids each matched pair. At a blocked vertex every
listed color is forbidden by exactly one neighbor, since each neighbor
forbids at most one. Slide by translating the neighbor's color across
the matching. The count statements below concern ordinary lists.

## Domination in a few lines

Suppose the list assignment has *some* solution $g$. Start with any
proper partial list coloring. Insert the missing vertices one at a
time. At each insertion the induced graph in use has a solution by
restriction of $g$, and the lists still have size at least the degree.
Apply the lemma to a minimal repair set. Each slide preserves all color
counts. The last placement adds one occurrence of one color. Thus the
final coloring dominates the original partial coloring in every named
color.

This includes solvable assignments on Gallai trees. On other connected
graphs, existence follows from the degree-list theorem and we recover
[Bernshteyn and Conley, Theorem 1.14](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/equitable-colourings-of-borel-graphs/D89E627F6AD71F5652DA3C8C61BB6A27).
For common lists it recovers the Kostochka–Nakprasit theorem from
Brooks. Starting with a largest independent set in one color then
gives Catlin. The repair lemma by itself does **not** prove existence.

The degree assumption matters. Take a star with two leaves, both
colored red, and a blank center. Give the center only red and each
leaf both red and blue. Both leaves must change. No simple path from
the center can visit both.

## Short paths

The classical ordinary-color result is due to
[Panconesi and Srinivasan](https://doi.org/10.1007/BF01200759).
Here is a deduction through degree lists with an explicit bound.
The [comparison](BROOKS_ROUTES.md) describes the earlier methods.

**Local form.** Any connected induced region $D$ containing the blank
and having a block other than a clique or an odd cycle contains a
simple path repair. Freeze everything outside and remove those
neighbors' colors from the lists. At each vertex there are still at
least as many colors as neighbors inside $D$. The degree-list theorem
of Borodin and Erdős–Rubin–Taylor gives a coloring of $D$, so the
lemma applies. The same conclusion holds if a vertex has a surplus
in its residual list, by greedy coloring toward it.

**Bound.** Let $k\ge3$, $\Delta(G)\le k$, $G$ be $K_{k+1}$-free and
every list have size at least $k$. For $n\ge 1$ put

$$R=2\bigl(1+\lfloor\log_{k-1} n\rfloor\bigr).$$

From any blank, fewer than $5R$ slides suffice along a simple path.
For common lists this improves the $2n+2$ bound in [the puzzle](BLANK.md)
for large $n$. We include the argument because controlling the radius
alone does not bound the number of vertices changed.

1. If there is a vertex of degree less than $k$ within distance $R$,
   slide to it on a shortest path, stopping as soon as possible.
   Otherwise the ball of radius $R$ is not a Gallai tree. Indeed, if
   it were, [Ghaffari, Hirvonen, Kuhn and Maus, Lemma 17](https://arxiv.org/pdf/1803.03248#page=14)
   would give at least $(k-1)^{R/2}>n$ vertices on its last level.
2. Take a breadth-first tree of the ball. Each non-tree edge closes
   a fundamental cycle with at most $2R+1$ vertices. We claim one
   such cycle or the union of two sharing a tree edge induces a
   non-Gallai subgraph. Its order is then at most $4R$.
3. To see the claim, suppose all these sets induce Gallai trees.
   Each is 2-connected, so each induces a clique or an odd cycle.
   A fundamental cycle inducing a clique must be a triangle. All
   vertices of a clique are on at most two consecutive levels, and
   the path in the tree can then have at most two edges. Two distinct
   fundamental cycles sharing an edge cannot have union inducing
   a cycle. Thus they induce a clique, and both are triangles.
   Each such triangle consists of a parent and two children. For
   each parent, adjacency among its children is transitive on
   distinct children, since two overlapping triangles induce a
   clique. Group each connected set of adjacent children with its
   parent. These cliques, the remaining isolated fundamental cycles
   and the unused tree edges partition the tree edges into subtrees.
   Each piece contains all its associated non-tree edges. Gluing
   these pieces along the tree gives a Gallai tree, a contradiction.
   Indeed two pieces share at most one vertex and a cycle passing
   through several pieces would give a cycle in the tree by replacing
   each excursion with its tree path.
4. Join the small witness to the blank by a shortest path. This
   adds at most $R$ vertices. The induced region still contains
   the witness, so the local form applies. There are at most $5R$
   vertices available to the simple path.

**Arbitrary labels.** For the puzzle we can even dispense with initial
properness. In the region just constructed, take the nearest occupied
vertex whose label is outside its list or agrees with an occupied
neighbor, including a frozen neighbor. Slide toward it along a shortest
path within the region. If we get there, its former label is now on
its predecessor. This wastes a neighbor on an unlisted color or gives
a repetition, since the other endpoint could not have been earlier on
the path. Thus we win. If no such vertex exists, the restricted
assignment is already proper for the residual lists. Edges between
frozen vertices have no bearing on the puzzle. A win in the improper
case means only that the blank sees a free color.

**Order of growth.** On the radius-$h$ truncation of the $k$-regular
tree leave the root blank. Give its children distinct colors. At each
other internal vertex give its children all colors except its own,
once each. On a simple path from the root, each internal blank sees its
old color on its parent and all the others on its children. On a tree,
backtracks cancel, so even a walk needs $h$ slides to win. This gives
the logarithmic lower bound already familiar from distributed Brooks.

## Verification

* [Chase.lean](../proofs/bk9-core/Chase.lean) proves `Board.chase` and
  `Board.compress`. A `Path` deletes each visited vertex from its
  remaining set. The Lean edge maps are permutations with inverse
  maps at the opposite ends. A partial matching on finite lists can
  be extended to such permutations using extra dummy labels outside
  the lists, a reduction on paper.
* [Dominate.lean](../proofs/bk9-core/Dominate.lean) proves the exact
  count for a path and `dominate` for any solvable degree-list instance.
* [ChaseLists.lean](../proofs/bk9-core/ChaseLists.lean) proves the
  local non-Gallai form for natural-number color names using the
  [first BK development](../proofs/bk9-core/Proof/BK9/GallaiForest.lean).
  The logarithmic estimate and arbitrary-label reduction are on paper.
* [chase.py](../research/blockers/chase.py) compares completions and
  paths on small examples. See [replay instructions](BLANK.md#checks).
