# A terminal class needs two neighbours

[Ore separation in Lean](BoundaryFeeders.lean) · [The colour change](BoundaryAcross.lean) · [The obstruction at an end](BoundaryEndLock.lean) · [The cut calculation](JOINTS.md)

Take a 5-critical graph $G$ of maximum degree five. Call vertices of
degree four low and those of degree five high. Suppose the highs
induce a nonempty union of disjoint triangles and each high meets
exactly two components of the graph induced by the lows.

Draw a link between these two components for each high. Direct it
towards each end at which it responds, as defined below. A terminal
class is a strongly connected class with no arrow leaving it.

**Theorem.** If all links entering a terminal class $C$ come from
one outside component $P$, then $G$ has a separating pair. In fact
$G$ is an Ore composition of two smaller 5-critical graphs.

For a class with just one component this is the
[earlier result](BoundarySources.lean). The difficulty with a larger
class is that the arrivals from $P$ may land at different components.
The tempting thing is to contract the class. But then we lose the
edges between the highs on its internal links. We will keep those
edges and use the extra choice of colour that one of them gives us.

## What a missing component forces

Assign integer weights to the vertices of a low component $D$,
summing to zero on each nontrivial block, including each bridge.
Write $s_D(x)$ for the sum on the neighbours of $x$ in $D$. A high
$x$ responds at $D$ if some such weighting gives $s_D(x)\ne0$.

A single contact responds, since we can [root a weighting](BoundaryPath.lean)
with value one at that contact. Every link thus has a direction.
By the [return lemma](BoundaryDirection.lean) every link within $C$
responds at both ends. At an arrival from outside, the single contact
is inside and the double contact is outside. The double may span an
arbitrarily long odd path of bridges.

In any four-colouring of $G-D$, each colour class has the same
$s_D$-sum, namely the total weight of $D$. Indeed, the colouring
fails to extend over $D$ by criticality, so
[block cancellation](BoundaryWeight.lean) applies. The same equation
holds on any failed boundary assignment with all the neighbours of
$D$ present. In particular, if we vary only the colour of one
responsive high, at most one choice can fail to extend over $D$.

Choose a tree of two-way links spanning $C$. Delete the low
components of $C$ and the highs representing the tree edges. Call
the remaining graph $R$. **Every colouring of $R$ lifts to a
colouring of $G-D$ for any chosen root $D$ of the tree.** Restore
leaves first. When restoring a component and its link to its parent,
the high on that link has at most two coloured neighbours. Of at
least two choices at most one fails on the component.
[Lean](BoundaryTree.lean)

## A colour gained at one arrival must show up elsewhere

Fix an arrival $y$ at $D$. Suppose we have two colourings of $G-D$.
In the first a colour $b$ is absent at $y$ and at its high neighbours.
In the second $y$ has colour $b$.

**Claim.** Some other high *off the tree* changes membership in the
colour class of $b$.

Suppose otherwise. We will keep track of an integer weighting $w$
for which every colour class has a fixed weight in all colourings of
the graph under consideration. We call this a conservation law.
For a family $B$ of components delete their lows, retaining every
high. Require that the law vanish on the remaining lows and that
every high of nonzero weight either touch $B$ or be adjacent to a
high representing a link internal to $B$. Call such a law local.

Choose a largest $B\subseteq C$ containing $D$ with a local law
having $w_y\ne0$. We can start with $s_D$. For a tree link $r$
from $B$ to $W\in C\setminus B$, choose a signature $u$ of $W$
with $u_r\ne0$. The [one-component calculation](JOINTS.md)
gives a local law after adding $W$ to $B$. Its coefficient at $y$ is

$$
 u_r(w_y-\mathbf 1_{r\sim y}w_r).
$$

By maximality this is zero. Thus every crossing tree link is adjacent
to $y$ and has the same weight as $y$.
[Lean](BoundaryLocalLaw.lean)

Compare the two colourings on the exterior of $B$. Some other high
$v$ of nonzero weight must change membership in colour $b$. By
assumption it represents a tree link. It cannot be adjacent to $y$,
since then it misses $b$ in both colourings. This excludes every
crossing link. A link internal to $B$ has weight zero, since its high
can be recoloured freely among at least two colours. Thus $v$ joins
two components $U,W$ outside $B$. By locality $v$ has a neighbour
$x$ representing a link internal to $B$.
[Lean](BoundaryBypass.lean)

Here is where we use the edge $xv$ of the original graph. Omit $x$.
The law still holds since $x$ has weight zero and every colouring
lifts. Now omit $U,W$ and $v$. In any colouring of what remains,
$v$ has at most one coloured neighbour, so **at least three colours
are available**. There are just three ways to account for them.

* At most one choice fails on $U$, since $v$ responds there.
* At most one fails on $W$, for the same reason.
* At most one succeeds on both, since $w_v\ne0$ and the restored
  lows have weight zero.

Consequently there are exactly three choices, one of each kind.
This gives the same calculation as before, now with three terms.
Choose signatures $s,t$ at $U,W$ with $s_v t_v\ne0$. For a colour
$a$ let $W_a,S_a,T_a$ be its three sums on the remaining graph.
Let $K_a$ be its conserved sum, and $M,N$ the totals of the chosen
low weightings. Then

$$
 \frac{K_a-W_a}{w_v}+
 \frac{M-S_a}{s_v}+
 \frac{N-T_a}{t_v}+
 \sum_{i\sim v\ \mathrm{remaining}} \mathbf 1_{c(i)=a}=1.
$$

The first three terms indicate the three choices just found. The
last accounts for the unavailable colour. Clearing denominators gives
a new law with coefficients on the remaining vertices

$$
 w'_i=s_vt_v w_i+w_vt_v s_i+w_vs_v t_i
       -w_vs_vt_v\mathbf 1_{i\sim v}.
$$

Put $x,v$ back with weight zero. The law is local on
$B\cup\{U,W\}$ because $v$ is now internal. And
$w'_y=s_vt_v w_y\ne0$ since $y$ misses $U,W$ and is nonadjacent
to $v$. This contradicts maximality and proves the claim.
[Counting](BoundaryThreeChoices.lean) · [Eliminating both components](BoundaryDouble.lean) · [Locality](BoundaryJump.lean) · [Conclusion](BoundaryNoCut.lean)

## Why there are at most four arrivals from one component

Colour $R$ and temporarily uncolour $P$. For each arrival $y$ in
turn, lift the original colouring to $G-D$ with its own landing $D$
as root. Pick a spare colour at $y$ avoiding its high neighbours in
that lift. Changing just $y$ to this spare must spoil $P$. Otherwise
we could colour $P$, lift again with the same root, and contradict
the claim. All low neighbours of $y$ belong to $D$ or $P$.

Suppose three arrivals are pairwise nonadjacent. Make their three
changes together. The [one-colour lemma](ONE_COLOUR.md) gives an
integer affine test of membership in a colour $a$ which has value
$n\notin\{0,1\}$ initially and a value in $\{0,1\}$ on every
failure. Thus all three changes toggle membership in $a$. Their
combined value is the sum of their three individual values minus
$2n$, again outside $\{0,1\}$. So $P$ extends and we can repeat,
using the same test.

In each round some colour occurs in just one change. Otherwise all
three would be the same transposition, impossible by
[binary closure](BoundaryPrivateColour.lean). If such a colour is
gained, lift before and after the round at that arrival's root.
We contradict the claim. So in every round a colour occurring just
once is lost and none is gained.

This cannot last three rounds. One of the first two starts with at
least two arrivals coloured $a$, since all three toggle. The third
must lose a private colour. The two leaving $a$ must take the same
colour, since otherwise one of them gains a private colour. The
next round thus starts with two equal non-$a$ colours and one $a$.
There is no private colour to lose.
[Lean](BoundaryOrbit.lean) · [Lifting the changes](BoundaryArrivals.lean)

Thus arrivals from $P$ use at most two triangles. By the
[three-trial lemma](THREE_TRIALS.md) no triangle contributes all
three vertices. This proves the [bound of four](BoundaryArrivalCut.lean).
The exclusion of three independent arrivals used no assumption about
separating pairs.

## The four arrivals

Assume now that $G$ has no separating pair and all arrivals at $C$
come from $P$. The [singleton case](ONE_COLOUR.md) excludes $|C|=1$.
Choose a leaf $D$ of a spanning tree of $C$. Thus $C-D$ has a
spanning tree, and **any** internal link at $D$ can be used to attach
$D$ to that tree. Call these links the exits at $D$.
[Lean](BoundaryEndTree.lean)

Recall why $D$ receives at least two arrivals. It has at least three
high neighbours, since otherwise deleting them separates it. The
[circuit lemma](LINK_CIRCUITS.md) allows at most two exits, as any
two can be joined avoiding $D$. If there is only one arrival then the
two exits have equal or opposite signatures for every weighting of
$D$. Root a weighting with value one at the single contact of the
arrival. The sum of all three signatures is odd, although it is
four times the total weight of $D$.
[Lean](BoundaryEntries.lean)

A second leaf receives at least two arrivals as well. So there are
exactly four, two at each leaf and two in each of two triangles.

Colour $G-D$ and fix this colouring $c$. Choose a certificate colour
$a$ for extending the colours of the highs over $P$. For each exit
$x$ attach $D$ by $x$ to our fixed tree on $C-D$, and let $R_x$
be the reduced graph described above. All four arrivals remain,
and the boundary of $P$ is unchanged.

For every $x$ and every arrival $y$, the preceding argument gives
a spare at $y$ which is legal in $R_x-P$ and spoils $P$. So the
change must involve $a$. If $y$ had colour $a$, its partner in the
same triangle could neither have nor take $a$. Hence **all four
arrivals can take the same spare $a$ for every choice of exit**.
This is the reason for fixing the certificate before choosing the
attachment.
[Lean](BoundaryTwoPairs.lean) · [Common boundary](BoundaryEndTrials.lean)

We want a change that preserves extension over $P$ and changes
exactly one of the two arrivals at $D$.

* If a triangle has one arrival at each leaf, interchange their
  colours. The two highs have the same other high neighbour and
  neither colour is $a$. So the change works in every $R_x-P$ and
  the certificate preserves extension over $P$.
* Otherwise each leaf receives a pair from one triangle. Each pair
  uses two of the three colours other than $a$. Pick a colour they
  have in common. Change its two occurrences to $a$. Each change
  alone spoils $P$, so together they restore it. Indeed, for this
  one transposition [binary closure](BoundarySameSwap.lean) supplies
  two boundary vertices such that doing the same thing at both
  preserves extension. Each fatal single change must hit the pair.
  Thus they are exactly the two vertices we change. They are
  nonadjacent, so this works in every $R_x-P$.

Let $y$ be the changed arrival at $D$. Restore $P$, then
lift to $G-D$ for each $x$. Among the high neighbours of $D$, only
$y$ and $x$ can have changed. The change at $y$ is the same for
every $x$. [Lean](BoundaryAcross.lean)

## Why even one such change is impossible

Take a weighting of $D$ detecting $y$. Write $i,j$ for the old and
new colours of $y$. Conservation leaves two possibilities for each
exit $x$.

| Old colour of $x$ | Signature at $D$ |
|---|---|
| $i$ | $s_D(x)=-s_D(y)$ |
| $j$ | $s_D(x)=s_D(y)$ |

If there are two exits, then by the circuit lemma their signatures
are opposite when their old colours agree and equal when they differ.
The table gives exactly the reverse. This is the same contradiction
as in the [no-fork lemma](BoundaryCircuit.lean).

So there is only one exit $x$. In the same two colourings the
equation for colour $i$ holds for *every* weighting. The contribution
of $x$ to that colour changes by one copy of its signature, with a
fixed sign, since it did so for the weighting detecting $y$.
Thus $s_D(x)=\pm s_D(y)$ for every weighting. Root a weighting
at the single contact of the **other** arrival. Once again the
total of the three signatures is odd. This proves the contradiction.
[Lean](BoundaryEndLock.lean)

We have proved that $G$ has a separating pair. Apply the
[critical pair decomposition](../bk9-core/Proof/CriticalSplit.lean)
to obtain the two smaller critical graphs. $\square$

## Scope

The result concerns a cut in the graph of low components, yet the
two vertices we obtain separate the original graph. The proof does
not identify them with the highs carrying the earlier forced cut.
In fact the three independent arrivals that produced that cut
cannot occur at all.

With no separating pair, every terminal class must now receive
links from at least two distinct outside components. The argument
above needs one certificate for all four arrivals. Different
outside components may give different certificates. [Leave one arrival free](FREE_ARRIVAL.md)
handles two families with arbitrarily many feeders, including some
arrangements with two sources each feeding two terminal classes.
The general case and the [density question](BALANCE.md) remain open.
