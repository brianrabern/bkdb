# What survives when we remove a join?

[Elimination](BoundaryEliminate.lean) · [Propagation](BoundaryPropagation.lean) · [The cut](BoundaryBasinLaw.lean) · [Terminal classes](BoundaryTerminalCut.lean)

**Update.** [A terminal class needs two neighbours](TWO_FEEDERS.md) rules out the three independent arrivals below. The calculation for one link is the first step of that proof.

Here is the problem with following one repair at a time. Three highs
leave the same low component and enter three different ones. We can
carry the missing component to each of the three destinations in turn.
But that gives three colourings. How do we compare the effects of all
three changes in **one** colouring?

Keep the equations, and throw away the intermediate colourings.

## The cut theorem

Let $G$ be 5-critical of maximum degree five, with the highs inducing
disjoint triangles. The highs have degree five and the lows degree
four. Form a multigraph on the components induced by the lows. A high
meeting exactly two components gives a link between them. Other highs
are allowed.

Give the vertices of a component $D$ integer weights summing to zero
on each nontrivial block, including each bridge. The signature of a
high at $D$ is the sum of the weights on its neighbours there, viewed
as a function of the weighting. Direct a link **towards** each end
where its signature is nonzero for some weighting. Call such an end
responsive. Each link has at least one direction. One of the two
components receives a single contact, and we can
[root a balanced weighting](BoundaryPath.lean) with weight one there.
A terminal class is a strongly connected class with no outgoing arrow.

**Theorem.** Let three pairwise nonadjacent highs link one component
$P$ to a terminal class $C$ outside $P$. There is one of the three
highs $y$ and a nonempty proper part $B$ of $C$ containing the landing
point of $y$ such that

* the links between $B$ and $C\setminus B$ are carried by one or both
  of the high neighbours of $y$, and
* every such high $x$ has the same weight as $y$ in **every** conservation
  law on the exterior of $B$. In some law this weight is nonzero.

Here the exterior is obtained by deleting all the lows in $B$, keeping
every high. A conservation law assigns integer weights to the highs
so that in every proper four-colouring of the exterior the weight of
each colour class is fixed. We give lows weight zero.

In particular, deleting the internal links carried by one of the
three arrival triangles disconnects the class. When $C$ is a single component the cut is impossible,
recovering the [parallel case](ONE_COLOUR.md). The theorem imposes no
bound on the number or sizes of the components.

## Eliminate one vertex

Suppose $w$ is conserved on a graph $R$, and vanishes on a low
component $W$ still in $R$. Let $x$ be a high with at most two
neighbours in $R-W$, responsive at $W$. Choose balanced weights on
$W$ as above and write $u_v$ for the sum on the neighbours of $v$
in $W$, with $u_x\ne0$. Write $b$ for the total weight on $W$.

The [block cancellation identity](BoundaryWeight.lean) says that
whenever a colouring of $R-W$ fails to extend over $W$, each colour
class has $u$-weight $b$. Thus at most one choice of colour at $x$
can fail. Every colouring of $R-W-x$ lifts to $R$.

Suppose $w_x\ne0$. At most one choice can succeed, since two successes
would change a conserved sum. So there are exactly two choices. One
works and one fails. The two neighbours use the other two colours.
[Lean](BoundaryPivot.lean)

Fix a colour $a$. Write $W_a,U_a$ for the two weighted sums on
$R-W-x$, and $m_a$ for the number of remaining neighbours of $x$
coloured $a$. If $c_a$ is the conserved sum on $R$, then
$$
 \frac{c_a-W_a}{w_x}+\frac{b-U_a}{u_x}+m_a=1.
$$
The first two terms say respectively whether $a$ is the successful
choice or the unsuccessful choice. Clearing denominators gives a
conservation law on $R-W-x$ with weights
$$
 w'_v=u_x w_v+w_x u_v-w_xu_x\,\mathbf 1_{v\sim x}.
$$
If $w_x=0$ this formula still works, since every colouring lifts.
We may put $x$ back with weight zero. This last step lets us use
different joins in different calculations and still end up on
exactly the same graph.

## Grow from each landing point

Start with a link $y$ from $P$ entering $D\in C$. It responds there,
since every link has a direction and $C$ is terminal. Criticality and
block cancellation give a law on $G-D$ with $w_y\ne0$.

Choose a largest subfamily $B\subseteq C$ containing $D$ whose exterior
admits such a law. Consider any arrow $x$ from $B$ to a component
$W\in C\setminus B$. Apply elimination to **any** law on the exterior
of $B$. The new law still vanishes on the remaining lows, since all
low neighbours of $x$ and of vertices in $W$ have been removed. Since $y$ misses
$W$ we get
$$
 w'_y=u_x\bigl(w_y-\mathbf 1_{x\sim y}w_x\bigr).
$$
This must vanish by maximality. A law with $w_y\ne0$ first gives
$x\sim y$. The same equation then gives $w_x=w_y$ for every law.

Every internal link in a terminal class responds at both ends by the
[return lemma](BoundaryDirection.lean). Thus if $B$ is proper we
have the asserted cut, and strong connectivity makes it nonempty.

It remains to see why we cannot reach all of $C$ from each of the
three arrivals. Suppose we could. Colour the exterior of $C$, which
is possible by criticality. All three highs now have low neighbours
only in $P$. Give each a spare colour avoiding its high neighbours.
Each change alone must spoil $P$, by its own conservation law.

By the [one-colour lemma and binary closure](ONE_COLOUR.md), making
all three changes together restores $P$, and some colour occurs in
just one of the changes. The highs are independent, so we now have a
second colouring of the same exterior. For that colour use the law
belonging to the unique change. Its sum has changed, a contradiction.
$\square$

## A local consequence

Two adjacent highs $x,y$ giving arrows $D\to W$ and $D\to Q$ with
$W\ne Q$ have identical signatures at $D$. Start with any balanced
weighting of $D$ and eliminate $x$ with $W$, leaving $x$ out. The new
coefficient at $y$ is $u_x(w_y-w_x)$. If it were nonzero, the two-choice
argument at $y$ with $Q$ would require two neighbours outside $Q$.
Only one high neighbour remains. [Lean](BoundaryJoint.lean)

Thus a one-way departure and a two-way departure from the same
component to different destinations cannot be adjacent.

## From the cut to the original graph

The cut is in the multigraph on low components. The new argument
keeps track of where a nonzero coefficient can come from. A change
of colour that bypasses the cut forces an edge of the original
graph joining two internal links on opposite sides. Removing the
near high makes a third colour available at the far one. We can
then eliminate two components at once. See
[the proof and the Ore separation](TWO_FEEDERS.md).
