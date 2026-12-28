# Brooks with one blank

See [the comparison with Landon’s proofs and earlier work](BROOKS_ROUTES.md)
and [the simple-path refinement](CHASE.md). The latter gives a
logarithmic bound and treats vertex lists. The argument below is
self-contained.

Put a label from $1,\ldots,k$ on every vertex but one. If a label
is missing from the neighbors of the blank, we win. Otherwise slide
any neighboring label into the blank, leaving its old vertex blank.

**Puzzle theorem.** Let $k\ge3$. On any connected finite simple graph
of maximum degree at most $k$ other than $K_{k+1}$, we can win in at most
$2n+2$ slides, from **any** initial labeling and any initial blank.

Adjacent labels may agree. The exceptional graph really can trap us.
Give its $k$ occupied vertices distinct labels.

**Brooks follows.** Insert vertices in any order, maintaining a proper
$k$-coloring. Leave the new vertex blank and play in its component.
Whenever we have to slide, the blank sees each color exactly once, so
the slide preserves properness off the blank. Fill the last blank with
a missing color. Thus on a $K_{k+1}$-free graph of maximum degree at
most $k$, every insertion succeeds. In fact we keep the entire multiset
of old colors and add just one color at each insertion.

Here are two proofs of Brooks using the same observation. The first
allows a permutation of colors in a component. The second proves the
puzzle theorem by slides alone.

## What a trip around a circuit tells us

Suppose the blank is at $x$ and every position we can reach sees all
$k$ labels. In particular each occurs once around the blank. Let $C$
be a component of $G-N[x]$. Call the neighbors of $x$ with a neighbor
in $C$ its *doors*.

**Observation.** If $y,z$ are different doors and $v\in C$ is adjacent
to $y$, then $v$ has the label of $z$.

Take a neighbor $u$ of $z$ in $C$ and walk the blank around

$$x,\ y,\ v,\ \ldots,\ u,\ z,\ x,$$

using a simple path in $C$, possibly $v=u$. Only two neighbors of $x$
change. Now $z$ has the old label of $y$, and $y$ has the old label
of $v$. The neighbors of $x$ still have all $k$ labels. So $y$ must
have received the old label of $z$. □

If there is no door to any exterior component, $N[x]$ is a clique.
Indeed, each neighbor has degree $k$ since we can slide there, and
all its neighbors lie in the $(k+1)$-set $N[x]$.

## First proof of Brooks

Take a smallest counterexample, remove $x$ and color the rest. In
every proper coloring with one blank the blank sees all $k$ colors,
and sliding preserves properness. So the observation always applies.

Suppose $C$ has just one door $y$. Slide from $x$ to $y$ (we name
moves by the motion of the blank). Permute colors in $C$ so that a
neighbor of $y$ in $C$ has the new color of $x$. This is legal since
the only door is blank. Now $y$ sees a repeated color.

Suppose $C$ has two different doors $y,z$. Write $a,b$ for their
colors. Every neighbor of $y$ in $C$ has color $b$, and every neighbor
in $C$ of any other door has color $a$. Interchange $b$ and a third
color inside $C$. Every boundary edge remains properly colored, yet
the observation fails at $y$.

Thus there are no doors. The resulting $K_{k+1}$ is a contradiction. □

## Second proof, by slides alone

Stop whenever we win. First walk to a vertex of degree less than $k$
if there is one. Otherwise walk to a leaf $x$ of a spanning tree, so
$G-x$ is connected. We can assume there is an exterior component $C$,
since otherwise we have the exceptional clique.

**We can put any prescribed label $t$ on some door without touching
$C$ and end with the blank back at $x$.** Move first to the neighbor
bearing $t$. Walk in $G-x$ to the first door, and return directly to
$x$. We cannot enter $C$ before meeting a door. The final slide puts
$t$ on that door. The first neighbor might itself be a door.

If there is only one door $y$, prescribe the label of a neighbor of
$y$ in $C$. One more move to $y$ produces a repetition at $x$ and
that neighbor.

Otherwise choose doors $y,z$ and respective neighbors $v,u$ in $C$.
Prescribe a label different from both labels at $v,u$. Say it arrives
at door $a$. If $a\ne y$, take the circuit in the observation with
doors $y,a$ starting through $v$. If $a=y$, use $z,a$ starting through
$u$. Either circuit must win by its end, since the forced equality
already fails.

Getting to $x$ takes at most $n-1$ moves. The delivery takes at most
$n-|C|$ since its interior is a simple path avoiding $C$ and $x$.
The last circuit takes at most $|C|+3$. This gives $2n+2$. □

## Keep every color class at least as large

Start instead with a proper coloring of **any induced subgraph**.
Insert the remaining vertices one by one. Each slide preserves every
color count, and each final placement increases just one count by one.
We may move the vertices of a color class, but none of the named
classes ever shrinks between insertions.

For example, start by coloring a maximum independent set red. When
we are done, the red class is still independent and at least as large
as the set we started with. So it is maximum. This is
[Catlin's theorem](https://www.sciencedirect.com/science/article/pii/0095895679900662).

Cranston and Rabern make exactly this connection on
[page 5 of *Brooks' Theorem and Beyond*](https://arxiv.org/pdf/1403.0479#page=5).
They credit the one-class increase to Kostochka and Nakprasit, who
used Kempe chains. For the sliding proof it follows just by counting
the labels.

## Where else does this work?

The useful freedom is to choose the label **before** knowing which
door we will use. A small untouched set limits what can arrive at
every possible door. [Four-cliques with six contacts](SIX_DOORS.md)
uses this idea when the blank moves between independent low vertices
and a whole clique takes the place of an edge.

See also [Landon Rabern's inductive proof in Lean](../proofs/bk9-core/BrooksLean/Brooks.lean).
The closest precedent for the circuit argument is
[Srinivasan’s 1992 report, Lemmas 4–5](https://hdl.handle.net/1813/6188).
[Panconesi and Srinivasan (1995)](https://doi.org/10.1007/BF01200759)
already gave logarithmic augmenting paths for ordinary coloring. See also
the shifting operation before Proposition 11 of
[On DP-coloring of digraphs](https://onlinelibrary.wiley.com/doi/full/10.1002/jgt.22535).
We make no claim of priority for these arguments.

## Checks

[Blank.lean](../proofs/bk9-core/Blank.lean) proves the observation
(`forced`), the first proof (`brooks`) and the common sliding lemmas.
[Slides.lean](../proofs/bk9-core/Slides.lean) proves that a nonempty
family of full positions closed under slides forces a clique (`rigidity`),
existence of a winning play (`play`), the exact increase (`Play.finish`),
simultaneous lower bounds (`populations`), the second proof
(`brooksViaSlides`) and Catlin's theorem (`catlin`). Both Brooks theorems start
from Mathlib graph definitions. The numerical length bound is on paper.
[blank.py](../research/blockers/blank.py) constructs and replays walks,
including tests on arbitrary improper labels.

To replay both proofs and the four-clique lemmas in a configured
`proofs/bk9-core` checkout, run

```sh
lake build BK9.GallaiForest
work=$(mktemp -d)
lake env bash -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  for f in Blank Slides SixDoors SixRules Chase Dominate ChaseLists; do
    lean -DwarningAsError=true -o "$1/$f.olean" "$f.lean"
  done
' bash "$work"
python3 ../../research/blockers/chase.py
python3 ../../research/blockers/blank.py
python3 ../../research/blockers/six_doors.py
python3 ../../research/blockers/precolor.py
```
