# A five-clique at degree eight

**Theorem.** Every finite simple graph of maximum degree at most eight with
no five-clique is seven-colourable.

This treats the degree-eight case of [Cranston and Rabern, Conjecture 1](https://arxiv.org/pdf/1305.3526).
The partition, witnesses, and terminal component come from the
[six-clique proof at degree nine](../proofs/k6-free/six-cliques.tex).
We use its [four-colour lemma](../proofs/k6-free/BK9/FourColours.lean)
directly on a graph. The last step counts possible high vertices against
the triangles in a fixed induced graph.

## Optimal partitions

Pass to a vertex-minimal induced counterexample. Omit a vertex $h$ and
partition the remaining vertices into a four-colourable $A$ and a
three-colourable $R$. Minimise $e(A)+e(R)-2|A|$ over all such triples.

If the hole has just $k$ neighbours on a side $X$ with palette of size
$k$, each sees a different colour in any colouring of $X$, since otherwise
we could colour the hole. We can transfer the colour of any neighbour
$u$ to the hole. The resulting change in cost is $k-1-d_X(u)$, nonnegative
by optimality and nonpositive since the new hole needs $k$ neighbours on
that side. Iterating along paths shows the component of $h$ in $X+h$ is
$k$-regular. It needs more than $k$ colours, so Brooks gives $K_{k+1}$.
This rules out equality on $A$, forcing $d_A(h)=5$ and $d_R(h)=3$.

Write $J=A+h$. Call a vertex in $J$ removable if deleting it makes $J$
four-colourable. Such a vertex has degree at least four in $J$ and at
most five by optimality (compare the costs of the two holes). Those of
degree five, called highs, are exactly the possible holes for this state
$(J,R)$. For each high $x$, the **mark** $Q=x+N_R(x)$ is a four-clique,
a component of $R+x$. Exchanging $x$ with any $p\in Q$ makes $p$ high.

A witness against $p$ is a vertex outside $Q$ seeing precisely $Q-p$
in $Q$. Permit $p$ if it has no witness. At most two vertices are
forbidden. Indeed, taking $x$ as hole, every witness lies in $A$.
In a fixed four-colouring of $A$, each $z\in Q$ sees all four colours
on its five neighbours in $A$. Suppose a witness $u$ against $p$ supplies
its colour uniquely at some $z\in Q-p$. Then $u$ needs at least three
neighbours in $A$, or we could recolour it and colour $z$. It also needs
three in $R\setminus Q$, or we could give $z$ the old colour of $u$,
give $u,p$ the same available colour from the other palette and use its
remaining two colours on $Q-\{p,z\}$. With the three neighbours in $Q$
this exceeds eight. Thus each witness uses three of the eight incidences
with a repeated colour, proving the assertion.

## A fixed part

Direct moves between states by allowing only permitted departures $p$
from marks. Choose a terminal strongly connected component and a
reference state $(J_0,R_0)$ in it. Every mark $Q$ occurring anywhere in
this component has, in every state, a permitted member $p$ in $J$ and
$Q-p$ as a triangle component in $R$. Indeed this holds after a permitted
departure. Along a walk, a high touching this triangle sees all of it.
It must equal $p$, since any other such high either completes a five-clique
or witnesses against $p$. Thus a step either leaves this configuration
alone or replaces the representative by a permitted one. Strong connectivity
proves the claim.

Minimise $|J\setminus R_0|$ within this component. Every high $x$ now
belongs to $R_0$, since otherwise one of the three members of its mark
in $R_0$ is permitted and decreases the minimum. Its reference triangle
$D_x=Q\cap R_0$ is a component of $R_0$. The other two members are in
$R$, so all neighbours of $x$ in $J$ belong to $B=J\setminus R_0$.
In particular the highs are independent.

## The nine-vertex component

By the four-colour lemma, $J$ contains a five-clique or has an $O_5$
component. Indeed $J$ needs more than four colours, has a removable
vertex, all removables have degree at most five and the degree-five
removables are independent. Only $O_5$ remains. It consists of two
nonadjacent highs $x,y$ joined to a triangle $T$, and a four-clique $F$
split into two pairs attached to $x,y$ respectively. It needs five
colours since $T$ forces the highs to agree and $F$ forbids this.
Consequently all removables lie in it. All nine vertices are removable
by the lemma on $O_5$ (or by colouring after each type of deletion).
The seven lows have degree four in $J$ and lie in $B$.

For any such low $t$, $R+t$ needs more than three colours. Ignore all
triangle components of $R$ that $t$ sees only partially. At least three
neighbours of $t$ must remain, since otherwise we could colour $t$ and
restore the triangles independently, giving its colour to a nonneighbour
in each. As $d_R(t)\le4$, **at most one neighbour in total** belongs
to partially seen triangle components. Thus every $p\in Q-x$ is
permitted. A witness against it would be a low adjacent to $x$ and would
see just two vertices of the triangle $Q-x$.

## Counting all possible highs

Fix one minimum state $(J_*,R_*)$. Use all states reachable from it
by permitted exchanges within $R_0$. They remain minima with the same
set $B$. Write $M$ for the union of their sets of highs, and $S=M\cap J_*$.
For each $x\in M$, all of $D_x$ belongs to $M$, by the preceding paragraph.
The fourth vertex of the mark is outside $R_0$ and outside $B$, so stays
in $R$ throughout. Exactly one vertex of each $D_x$ therefore lies in
$J$ at every state. Since reference triangles are components, they
partition $M$ and $|M|=3|S|$.

Let $L$ consist of the vertices of degree two in $B$ with a neighbour in
$M$. Each $x\in M$ sees exactly three vertices in $L$, namely its $T$
when high. Its two neighbours in $F$ have degree three in $B$.
If $x$ sees $t\in L$, it sees all of the fixed triangle $t+N_B(t)$.
Thus at most one vertex of each reference triangle sees $t$, since two
would form a five-clique with that fixed triangle.

In a state with a high adjacent to $t$, the neighbours of $t$ in $J$
are its two triangle mates and the two highs. Every further neighbour
in $M$ lies in $R$, in a triangle component containing two members of
its reference triangle. This component is seen only partially by $t$.
The low-vertex bound therefore gives $d_M(t)\le3$. Counting edges yields
$3|M|\le3|L|$.

Finally every $t\in L$ has a neighbour in $S$. Start at a state where
a neighbour is high and trace the path backwards. If a step introduced
a neighbour in $M\cap J$, that vertex became high, so $t$ also sees the
other high, already in $J$ before the step. Thus a neighbour was present
all the way back to the initial state. The initial $T$ sees **two**
members of $S$ per vertex. Counting again gives
$|L|<3|S|=|M|$, a contradiction.

## Verification

The public [Lean statements](../proofs/k6-free/Eight.lean) include a
formulation using only Mathlib's finite vertex type, neighbourhood
cardinality, clique and colouring definitions. Run
`bash proofs/k6-free/verify-eight.sh` from the repository root to build,
audit and replay both formulations.

The partition and tracking modules adapt code from
[cvlessis/bkdb](https://github.com/cvlessis/bkdb/tree/a55194fa06f1c2565f0b5aa75189381d5938d78d/proofs/k6-free).
[Ore](../proofs/k6-free/Eight/Ore.lean) applies its four-colour lemma.
[Low](../proofs/k6-free/Eight/Low.lean),
[Choices](../proofs/k6-free/Eight/Choices.lean) and
[Count](../proofs/k6-free/Eight/Count.lean) give the partial-triangle
bound, the exchange triples and the final count.
