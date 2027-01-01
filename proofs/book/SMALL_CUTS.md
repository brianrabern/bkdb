# What does a closed shuffle preserve?

[The v3 shuffle](SHUFFLE_TALK.md) · [Abstract lemma](SmallCutWalk.lean) · [Application](SinkSmallCuts.lean) · [Deleting a fixed vertex](SinkFixedCut.lean)

Wang's [cycle-rank paper](https://doi.org/10.5281/zenodo.25858837),
especially Lemma 3.1, suggested the following question. Can we see
the bridge invariant in the original shuffle, with its different
partition cost?

**Yes. Count cuts instead of edges.** The same proof lets us
delete a fixed vertex for the whole walk.

## A counting lemma

Take any closed walk of vertex exchanges. Write one step as
$S+x\longrightarrow S+y$. Fix a nonnegative integer $k$.
Suppose at every step

* both $x$ and $y$ have more than $2k$ neighbours in $S$, and
* no cut of $G[S]$ with at most $k$ edges separates two neighbours of $x$.

**Then no such cut separates two neighbours of $y$ either.**

**Proof.** Count cuts of size at most $j$, for each $0\le j\le k$.
Distinguish the two shores and allow an empty shore.

Each such cut of $S$ extends uniquely to $S+x$. Put $x$ with
all its neighbours. Conversely, restricting a cut of $S+x$ to $S$
can only decrease its size.

For $S+y$ restriction is still injective. If both placements were
possible, $y$ would see at most $j$ vertices on each shore.
Thus the count can only decrease in a step. Going round the walk,
it stays constant.

Now take a cut of $S$ of size **exactly** $j$. It must extend to
$S+y$ with at most $j$ edges, so no edge at $y$ crosses it. $\square$

Using the actual cut size matters. A cut with no edges could
otherwise acquire a bridge. See [options and count](SmallCutTrace.lean)
and [recurrent](SmallCutWalk.lean). The abstract lemma uses neither
criticality nor a partition potential.

## Two applications to the original proof

Each actual departure in a sink has a return walk. The departing
high $x$ uses all five of its side edges in a 5-critical witness $J$.
The incoming vertex $y$ has five neighbours in $S$ as well.

**Take $k=1$.** Any cut splitting $J-x$ into nonempty shores $A,B$
satisfies
$$
8\le |\delta_J(A)|+|\delta_J(B)|=2e_J(A,B)+5.
$$
So all five neighbours of $x$ are together across every cut of $S$
of size at most one. By the lemma, the five neighbours of $y$ are
also together across every such cut. The two groups may lie in
different components.

In particular, an edge on the continuing vertices is a bridge
before the exchange exactly when it is one afterwards. A cut
witnessing the bridge restricts to the same cut edge in $S$, and
it extends on either side of the exchange without adding an edge.
This recovers the nonbridge edge invariant in
[Wang's move lemma](https://github.com/HongyangWangust/Borodin-Kostochka-Cycle-Rank/blob/main/CycleRank/moves/Correspondence.lean)
for our moves. See [Departure.together](SinkSmallCuts.lean).

**Delete a fixed vertex $z$ and take $k=0$.** Here fixed means
present and nonreleasable, which persists throughout our sink.
At least four neighbours of each exchanged vertex survive.
If $z$ belongs to $J$, it is low. A separating pair of a
5-critical graph of maximum degree five consists of two highs,
by the [degree calculation](../bk9-core/Proof/PairDegrees.lean)
at an Ore separation. Hence $J-x-z$ is connected. If $z$ is outside
$J$, use the connectivity of $J-x$.

Apply the lemma to the walk with $z$ deleted throughout. **All
surviving neighbours of $y$ lie in one component of $S-z$.**
See [Departure.together_off_fixed](SinkFixedCut.lean).

## What this buys

For a proposed exchange, find a bridge or a fixed vertex separating
two surviving contacts of the newcomer. That rules out the exchange
on a closed walk, without having to follow the first return.

The result concerns moves. A trial need not have a return walk.
Also, Wang allows one continuing release to be lost in a move.
Our second application uses [persistence in our own shuffle](Persistent.lean).
The two settings need to be kept separate.

Wang's single omitted vertex and cycle rank simplify the supply of
exchanges. His [proof guide](https://github.com/HongyangWangust/Borodin-Kostochka-Cycle-Rank/blob/main/docs/Correspondence.md)
explains the use of Kostochka–Yancey in Lemmas 3.2 and 3.3. Our cut
argument leaves the same central question open. What guarantees
a useful departure when all prospective contacts lie in one piece?

[Deleting a whole fixed four-clique](BLOCK_CUTS.md) extends the
second application and shows exactly what cut is necessary for
a fixed edge to separate incoming contacts.
