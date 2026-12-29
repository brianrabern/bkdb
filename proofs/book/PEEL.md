# Which triangle should we peel?

[The shuffle](SHUFFLE.md) · [Lean proof](OrePeel.lean) · [Dependency check](CompareAudit.lean)

To work backwards through an Ore construction, we want to delete a
triangle of lows and identify its two common neighbours. How do we
know the smaller graph is still Ore? We get to choose the triangle.

**Lemma.** Let $J$ be a 5-Ore graph of maximum degree at most five
whose degree-five vertices induce disjoint cliques. Unless $J=K_5$,
it has a triangle of degree-four vertices with two common nonadjacent
neighbours such that deleting the triangle and identifying the two
neighbours gives a 5-Ore graph.

**Proof.** In the last composition, delete $xy$ from the edge child
$F$ and split a vertex of the other child into $x,y$. Each of $x,y$
keeps at least three edges of $F$ and together they take at least
four new edges. Thus each keeps three and takes two. In particular
$x,y$ are low in $F$ and high in $J$. The highs of $F$ induce the
same graph in $J$.

If $F=K_5$, take the other three vertices. Peeling them recovers
the split child.

Otherwise choose the triangle inductively in $F$. Its two common
neighbours are high by the construction, so neither is $x$ or $y$.
They stay high and nonadjacent in $J$. Thus neither $x$ nor $y$
can belong to the triangle, for then a high would see two nonadjacent
highs.

So the edge $xy$ misses all five vertices involved in the peeling.
Peel in $F$ first and perform the same composition on $xy$. This
constructs precisely the graph obtained by peeling in $J$. $\square$

When $J$ is critical the smaller graph is critical by the usual
separating-pair argument. Its merged vertex is low and all remaining
degrees are unchanged. We may therefore repeat the lemma, losing
four vertices each time. Reversing the steps builds $J$ from a
five-clique by repeatedly splitting a low and adjoining a triangle.

## The first split above nine

There was a second use of density hidden in the argument about
releasing lows. Here is the direct observation that replaces it.

The nine consists of a triangle, its two nonadjacent high tips,
and a four-clique. Each vertex of the four sees exactly one tip.
A low that sees every high in each high component it meets cannot
lie in the triangle. This property passes down through a peeling.

Suppose we split a vertex of the triangle. Each old tip now sees
one of the new high tips. A surviving candidate in the four sees
its old tip but neither new tip, a contradiction. Thus whenever
a candidate survives, the first split above nine is in the four.

## Scope

[The choice and the induction](OrePeel.lean) are
`FiveOreOn.choose_peel` and `FiveOreOn.peel_splits`.
[The nine-vertex observation](OreSlack.lean) is in `first_split`.
[The residue argument](OreResidue.lean) keeps the chosen triangle
through the [last split](SplitBridge.lean), with either name for
the identified vertex.

The audit traces the proof terms through `ore_nine` and
`no_ore_minimum`. Neither uses the critical density theorem.
The non-Ore [fork](HighFork.lean) and [count](Count.lean) still use
the bound on the number of lows.
