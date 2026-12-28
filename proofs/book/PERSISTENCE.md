# The tree left behind

[Supply and walks](ActiveRow.lean) · [Persistent trials](Persistent.lean) ·
[Finite system](Motion.lean)

Fix a side $X$ of a selected partition. A **trial** exchanges a clear or large
release $x$ with a vertex $w$ of its opposite four, staying in the
selected family. A **move** also requires a witness $J$ on $W$ with
$x$ high, another release adjacent to $x$, and either nine vertices in $W$ or
no detachable four at $x$. Here a detachable four means the four interior vertices on the
split side of an ordered two-vertex separation of $J$ with $x$ in the
separator. The proof uses the counted trees of the primary cost, the
bridge colouring below and the two-shore decomposition already in
the Lean library. It addresses the trial and move questions in
[the proof note](three-edges.tex), pages 1–2 and 4.

**Result.** In a sink, take $p\ge2$ releases in one group, all
clear or including a large nonclear member. Here large means lying in
a seven-clique.
Choose $p-1$ spares once. Throughout every walk of moves on this side,
each member of this domain currently on $X$ can try every member on
the other side. At an eligible high the trial is a move. Each initial
move has a return walk on which all the new members keep their
trials against the departing high until first contact. The slack set
in the return count must include every old release of witness-side
degree four. [Selected.active](ActiveRow.lean) gives the precise
statement, with the more general walk in [Domain.walk](DomainWalk.lean).

## Why a release persists

Write $X'=X-x+w$. Any other release $v$ sees $x$ exactly when it
sees $w$, by separation and universality in the carrier. Hence it
still has five neighbours. If it ceases to release, some counted tree
in $X'-v$ touches $v$. Look in the common graph $X-x-v$.

* A tree avoiding $w$ must touch $x$, since otherwise it would
  already obstruct the old release of $v$.
* In a tree containing $w$, its root four extends to a five. If $v$
  sees $w$, it completes the new opposite four. If $w$ is clear, the
  omitted root four and its backing carrier fit into eight places.
  If $w$ is large, two overlapping sevens give the same confinement.
  Either way $v$ would belong to the root four, which is impossible.
  So $w$ has all five contacts left. Three are in its root four,
  leaving **two disjoint branches**. Each touches $v$ because $w$
  releases in $X'$, and then touches $x$ because $v$ released in $X$.

Every such tree or branch touching $x$ contains every remaining
release mate of $x$. Indeed, all side edges of a high are witness
edges. If $v$ is outside the witness, connectivity and the incidence
count rule out a tree containing $W-x$. Otherwise either the tree
contains $W-x-v$ or its intersection with this set is a detachable
four, as proved below. The latter case is allowed only at nine.
Then the three vertices on the other shore all see both $x$ and
$v$. These two tips are nonadjacent, so none of the three can
release. Thus the two disjoint branches would have to contain the
same mate, since $v$ misses $w$ and cannot itself be the mate.

In the first case the tree misses $w$. It must contain the other group
member unless that member is $v$. This leaves adjacent $x,v$, ruling
out the separating pair and forcing the whole remainder into the tree.
A common witness neighbour in the tree would release and see $w$.
So the contacts of $x,v$ in the tree are disjoint. The following
colouring now contradicts criticality. See [TreeBarrier](TreeBarrier.lean)
and [PersistRelease](PersistRelease.lean).

## Precolouring two vertices outside a tree

Give the two vertices colours 0 and 1, whether or not they are adjacent.
Each forbids its colour at at most five vertices of the tree. The two
sets of bans are disjoint. Neither covers a whole four, since this
would give a five on the original side. We can colour the whole tree
and then restrict to the witness.

**Charge one for each original ban and three for each extra ban.**
Allow a total of five for each colour separately. Split the tree at
a bridge. For colour 0 some side has spent at most two. Forbid 0
at its end of the bridge. Do the same for 1, possibly on the other
side. Colour the two trees recursively. The bridge can now have
a conflict only in colours 2 or 3. Interchange them on one side.

On a single four each colour has an available vertex. Indeed, with
an extra ban there can be at most two original bans of that colour.
At most two vertices forbid both colours, since each such vertex
needs an extra ban. Thus we can put 0 and 1 at distinct vertices
and use 2 and 3 on the others. See [TreePaint](TreePaint.lean).

A common witness neighbour of the two deleted vertices in a tree
releases. Its three block mates count even if they lie outside the
witness. After deleting this neighbour, a counted component at the
remaining triangle would have to complete the triangle again. It
cannot use either deleted vertex, by the witness remainder lemma,
and inside the original tree the four is unique. See [TreeContacts](TreeContacts.lean).

Now suppose only a proper shore lies in the tree, still with
disjoint contacts. At a separating pair the degree cap forces
three contacts per end on the edge side and two on the split side.
If the tree contains the edge side, restore the edge. Each end
forbids its colour just three times, so the same argument colours
the restored critical graph. On the split side, $t\ge5$ vertices
in a tree have internal degree sum at most $4t-6$ by splitting
at a bridge. Four more contacts cannot give minimum degree four.
Hence the split side has just four interior vertices. See
[TreeShore](TreeShore.lean).

## Why trials exclude a missed vertex

For *any* witness on $X$, if $w$ sees a vertex $v\ne x$ of that
witness then $x$ sees $v$. The trial source need not lie in the
witness. Suppose it misses $v$. Then $v$ was fixed and low. It still
has its four witness contacts and has gained $w$.

For every counted tree touching $v$ after deleting it from $X'$, take
the tree itself if it avoids $w$, or a branch off the root four at
$w$ otherwise. This gives a tree in the common graph touching $v$.
No common witness neighbour of $x,v$ can lie in it. Such a neighbour
would release and see $w$, and in the branch case it would have to
lie in the root four. A proper shore would force $v$ high. The
whole remainder would extend the two colours by [TrialTree](TrialTree.lean).
Thus each tree costs a distinct contact beyond the five already
listed. Reinsertion saves five, so $v$ now releases. Separation at
the new state forces it to see $x$, a contradiction. See
[Trial.sees](TrialLaw.lean).

## Only count the overlap

The fixed set can only shrink along moves, so it is constant in a
sink. Let $A=W-x$ and let $T$ be the witness at first contact. The
return calculation needs the degree bound only at $v\in A\cap T$
inside $A\cup R\cup T$, where $R$ consists of the vertices retained for
reverse trials, including the replacement. See [Walk.first](Walk.lean).

If $v$ is fixed, it was low in the old witness, so $A-v$ is connected.
It contains the unchanged group mate, still a release. Every other vertex
of $R$ sees that mate, so adjoining $R$ preserves connectivity. A counted tree
after deleting $v$ that meets $A-v$ contains this mate and must touch
$v$ twice. Otherwise a branch at the mate would obstruct its release.
Hence any contact beyond the four returning witness edges would make
$v$ a release. For a release the ordinary five-edge bound suffices.
This proves [overlap_capacity](ShoreCapacity.lean) directly.

## Scope

[Motion](Motion.lean) constructs the state space and transitions,
and reduces the remaining input for this choice of moves to boards
at sinks. [Rows at a sink](SINK_ROWS.md) covers the nonclear groups
with two highs, including the reserved exception. [Local choices](SIMULTANEOUS.md)
give the board rules. [Local geometry](LOCAL_GEOMETRY.md) constructs
the non-Ore census and uses the order-nine departure in the small
terminal argument. [The true-twin argument](TWINS.md) lets the mate
stay put and shows that only a stationary nine can remain.
The unconditional theorem in the original proof is not used to
build the board.
