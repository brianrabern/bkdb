# Where does an exit lead?

[Cycle rank and cuts](SMALL_CUTS.md) · [Low four-cliques](BLOCK_CUTS.md) · [The v3 argument](SHUFFLE_TALK.md)

In the usual shuffle, removing a high breaks one obstruction.
Others may remain. What if we insist on breaking **all** of them
with the same deletion?

Here is a way to do it. It gives four alternatives on the same
coloured side. It also gives a way to follow an exit. If the exit
misses the blank, it leads to a second five-clique disjoint from
the first. The question is whether the exits can all be accommodated.

## One blank

Work in a minimum BK counterexample at degree nine. Leave one
vertex $x$ blank and split the rest into **four-colourable** parts
$X,Y$. Split an eight-colouring of $G-x$ to get started. Minimize
$e(X)+e(Y)$, varying the blank too. We will break ties using
[Wang's cycle rank](https://doi.org/10.5281/zenodo.25858837).
Wang starts with two $K_5$-free parts and minimizes cycle rank
directly. The distinction matters for which exchanges are legal.

Neither part can take $x$. Hence $x$ has at least four neighbours
in each, say exactly four in $Y$. Both $X+x$ and $Y+x$ have maximum
degree at most five. Indeed a vertex of $X$ with six neighbours in
$X+x$ has at most three in $Y$. Moving it across keeps both parts
colourable and saves edges. See [ColourMinimum](ColourMinimum.lean).

For an uncolourable set $U$ let $P(U)$ consist of vertices whose
deletion makes $U$ four-colourable. These are precisely the vertices
common to every 5-critical subgraph of $G[U]$. Call such a subgraph
a witness. Call an edge used if it belongs to some witness in $U$.

**Common blank lemma.** If $P(U)$ is nonempty, then either it
induces a five-clique or one of its vertices has at least five
used edges.

Indeed, if each has at most four, every witness must use the same
four edges at each such vertex. Hence all their other ends belong
to $P(U)$ too. Follow paths in any witness. By connectivity its
whole vertex set is $P(U)$, and by Brooks it is a five-clique.
See [four_used](CommonBlank.lean).

Apply this to $Y+x$. Every possible blank has degree at most four
there, or choosing it would save edges. Thus $Q=P(Y+x)$ is an
**isolated five-clique** in $Y+x$. Leave any $y\in Q$ blank and
keep $X$ exactly as it is. All five choices attain the minimum.

Next try $U=X+y$. If it is $K_5$-free, the lemma gives a possible
blank $v$ with five used edges. Call $v$ a pivot. Deleting it
keeps the edge minimum, since we put at most five edges in and
took five out. In particular $y$ had five neighbours in $X$.
Now $v$ has exactly four across and the argument can start again.
Different witnesses may supply the five edges of the pivot.

## Why the cut argument survives

First look at the departing pivot $v$. Any two witnesses use
at least four of its five edges apiece. Thus **they share at least
three neighbours**. In a witness $J$, every nontrivial cut $A,B$
of $J-v$ satisfies
$$
8\le |\delta_J(A)|+|\delta_J(B)|=2e_J(A,B)+d_J(v).
$$
Each cut of $J$ costs at least four edges by permuting the four
colours. Thus no cut with at most one edge in $U-v$ separates any
two of the five contacts, even if they come from different
witnesses. See [Pivot.bridges](BlankPivot.lean).

We can also prescribe a four-clique $D$ in $X$ and ask about
insertions for which each of its vertices has degree at most
four in $U$. Each witness meeting $D$ uses all of $D$ and every
edge at it. By the [low block lemma](BLOCK_CUTS.md) each witness
stays connected after removing $v$ and $D$. The remainders still
intersect. If a shared neighbour lies in $D$, both witnesses
contain all of $D$. Some vertex of $D$ misses $v$ by $K_5$-freeness.
Its fourth neighbour survives in both witnesses.
See [Pivot.off_four](BlankFour.lean).

Now pass both conclusions to the incoming $y$.

1. Among edge minima minimize the sum of the cycle ranks. This is
   equivalent to minimizing the product of the numbers of oriented
   zero cuts of $X$ and $Y$. A graph with $c$ components has $2^c$
   such cuts, counting empty shores.
2. Orient so that the blank has four neighbours in $Y$. Either take
   $D=\varnothing$, or prescribe one four-clique contained in $X$
   with degrees at most four there, provided such a minimum exists.
   Among these choices minimize the sum of the numbers of oriented
   cuts of size at most zero and at most one in $X$, and of size
   zero in $X-D$.

Cycling the blank in $Q$ leaves $X$ unchanged and the other part
isomorphic. On inserting $y$ none of the three cut counts increases.
On removing the pivot all three stay unchanged by the preceding
argument. Both statements use the [unique placement of a vertex
on a small cut](SMALL_CUTS.md). Even off $D$ at least one contact
survives. The opposite part is unchanged during this turn. Thus
the rank minimum is preserved and all three counts are equalities.
Every old cut extends without spending another edge.

Consequently, **for every such $y$ at once**, no bridge separates
its contacts in $X$, and the surviving contacts lie in one component
of $X-D$. For the guarded version the degree condition on $D$ must
hold in $X+y$. The choice of the minimum can depend on $D$.
See [BlankRank](BlankRank.lean), [Ranked.advance](BlankTurn.lean)
and [Ranked.board](BlankExchanges.lean).

## Follow an exit

Suppose $X+x$ is $K_5$-free. Fix **any** witness on $W$ in $X+x$.
If one of the preceding alternatives $y$ sees both $W-x$ and its
complement in $X$, there are at least two edges across this cut.
Each uses a different low of the witness. Indeed each vertex in
$W$ uses at least four of its at most five places there. Call the
end in $W-x$ of any such edge an exit.
See [Ranked.two_exits](BlankExchanges.lean).

**Every exit $z$ has exactly four neighbours in $Y$, and $Y+z$ is
not four-colourable.** In fact this holds for every $z\in X$ of
degree five in $X+x$. Suppose we could move it across. It takes at
least four edges out and puts at most four in. Equality requires
$z$ adjacent to $x$. But then at another edge minimum $x$ sees
just four in $X-z$, forcing a five-clique in $X+x$, impossible.

All four opposite contacts of $z$ belong to every witness of $Y+z$
and are connected in $Y$, since removing $z$ leaves the witness
connected. If one is in $Q-x$, they must be precisely $Q-x$. In
this case $z$ sees $x$ too. Otherwise blanking one of those four
in place of $x$ gives $z$ degree six on the restored side.
See [Best.exit_opposite](BlankOpposite.lean).

Here is what we can do with a blocked transfer. Keep the original
blank $x$ out. Move $z$ to $Y$ anyway. The two parts now have at
most the original total edge count. Exactly one part, say $A$, is
uncolourable and deleting one of its vertices suffices. Call the
colourable part $B$.

**While some vertex in $P(A)$ has degree at least five in $A$,
move any such vertex to $B$.** This saves at least one edge. If
both parts were now colourable we would beat the original minimum.
So the arriving vertex needs at least four neighbours in $B$.
The degree bound forces exactly five on departure, four on arrival,
and **no edge to $x$**. The roles reverse. Each step saves exactly
one edge, so the process terminates.

At termination all possible blanks in the blocked part have degree
at most four. The common blank lemma gives an isolated five-clique.
See [Blocked.fall and Blocked.finish](BlankDescent.lean).

**If $z$ missed $x$, the terminal five is disjoint from $Q$.**
The initial transfer then saved an edge too. The four neighbours
of $x$ originally in $Y$ remain together on their side, since no
subsequent transfer sees $x$. If one of them, say $u$, belongs to
the terminal five, delete $u$ and put $x$ back on that side. We
can colour it since $x$ has only three neighbours left there.
This saves another edge and gives a better one-blank pair, a
contradiction. See [Best.distinct_five](BlankTerminal.lean).

## What remains

The edge minimum guarantees five choices of blank. It does not
yet guarantee a choice restoring a $K_5$-free side. Even given
such a choice we have no argument that some replacement must
straddle the cut of an old witness, or that different exits cannot
end at the same second five. A terminal five is isolated on its
own side only. In particular its existence is consistent with the
ambient clique bound.

These statements use a new family of colourable pairs. The v3
proof still uses critical density. The most useful next test seems
to be whether one can use **two** transfers together, starting with
the two different exits on the same cut. Both start with the same
colourable $Y$ and the same blank. The individual descents do not
preserve a common colouring along the way.
