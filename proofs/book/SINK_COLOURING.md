# One colouring for all the witnesses

In a critical graph one can delete a vertex and colour what remains.
In the shuffle there may be many critical graphs, and deleting a
vertex of one may do nothing to the others. How can we use the
same colouring to test all our choices?

Leave as few fixed vertices blank as possible, allowing the position
to vary. Keep every release coloured. Here is one consequence.

**Fix an incoming vertex. At most two departures can put a hole
in a fixed component containing a blank, even if they do it in
different components of different witnesses.**

The reason is that the incoming vertex must see all four colours
even after we delete all these departures at once. It has at most
six neighbours on the old side.

[What can one spare do?](TWO_BLANKS.md) strengthens this bound by counting the blanks lost in each departure. It also shows that the eight contacts below must lie in eight different fixed components.

## The two departures

Work on one side of a [selected shuffle sink](SINK_INVARIANT.md)
under the minimum counterexample hypothesis. Write $X_s=F\cup R_s$
for the side at position $s$, with fixed vertices $F$ and releases
$R_s$. A **hole** is a fixed vertex with fewer side neighbours than
it has at some position of the sink. A **blank** is a vertex we
have left uncoloured. A witness is a 5-critical subgraph of the side.

Choose $s$, $B\subseteq F$ and a proper four-colouring $c$ of
$X_s\setminus B$ minimizing $|B|$ in the sink. This is possible
since the releases alone are colourable. Every witness needs a
fixed vertex. See [few_blanks](SinkCover.lean).

Fix a spare $i$. Let $Q$ consist of departures $x$ for which the
legal exchange $x\to i$ leaves a hole in some connected subset of
$F$ containing a blank $z$. Both the subset and $z$ can depend on $x$.

At the new position no witness meets that connected set, by
[component_clear](HoleReset.lean). Thus

$$
(X_s\setminus B)-x+i
$$

is uncolourable. Otherwise we could restore $z$ and still have a
colourable graph, since any critical subgraph created by restoring
$z$ would contain it. This would save one blank.

Consequently $i$ sees all four colours in $(X_s\setminus B)-x$
for every $x\in Q$. The departures are pairwise adjacent by the
shuffle rule for releases meeting the same spare. So for each colour
there is at most one member of $Q$ of that colour. Apply the test
for that member, or any member if there is none. Provided $Q$ is
nonempty, all four colours occur on neighbours of $i$ in
$X_s\setminus(B\cup Q)$. Since $i$ is adjacent to every vertex of
$Q$ and has only five neighbours on the side after a swap,

$$
|Q|+4\le 6.
$$

Moreover, each $x\in Q$ has a neighbour of $i$ outside $B\cup Q$
of colour $c(x)$. Such a vertex misses $x$, so it is fixed by the
same shuffle rule. It gains a neighbour in the exchange and hence
was a hole at $s$. Two departures require different old holes.
At equality the other four neighbours are rainbow and $i$ misses
every blank. See [FewBlanks.simultaneous](SinkSimultaneous.lean).

## What happens farther away?

Keep $s,B,c$ throughout. Let $D$ be the set of fixed vertices
belonging to a witness **anywhere in the sink**. Write
$Y_t=R_t\cup D$.

**Common colouring lemma.** At every position $t$ we can transport
the release colours of $s$ to a proper colouring of $R_t$. With
this one colouring there is a family of at least $|B|$ distinct
components of $G[D]$ with the following properties.

* Every witness at $t$ contains a whole member of the family.
* No member can be coloured compatibly with the releases. It has
  no hole at $t$, and at each of its vertices the neighbouring
  releases have distinct colours.
* Each member meets $B$ or contains an old hole $v$ where a
  new neighbour brings in the colour $c(v)$.

The transport may depend on $t$. It is chosen before the witness.
Only the release colouring is guaranteed proper after transport.

**Proof.** We first explain why we can work with whole components.

At a fixed vertex of a witness every neighbour in $Y_t$ belongs
to the witness. Indeed, the pendant tree lemma puts any missed
neighbour in a counted tree of fours attached by just that edge.
A release in the tree would force a second attachment. So the
tree is fixed, and the [fixed trace argument](FixedTrace.lean)
preserves its isolation after removing the attachment vertex at
every position. A witness there containing the attachment vertex
misses the tree by the remainder lemma. One avoiding the vertex
and meeting the tree would be confined to it, contrary to minimum
degree four. Thus the missed neighbour could never belong to $D$.

It follows that a witness contains every component of $G[D]$ it
meets. Further, when $v\in D$ occurs in a witness its degree in
$Y_t$ is four by the fixed low lemma. Removing $F\setminus D$
subtracts the same number of neighbours at every position. By the
[degree invariant](SINK_INVARIANT.md), at every $t$ we have

$$
d_{Y_t}(v)=4-\mathbf 1_{H_t}(v),
$$

where $H_t$ denotes the holes at $t$. See [SinkTrim](SinkTrim.lean).

Now [project](SinkTransfer.lean) from $s$ to $t$ using a return
walk from $t$ to $s$. The resulting bijection $p$ fixes common
vertices and identifies the release graphs. Give $p(x)$ colour
$c(x)$ for every old release $x$. At each fixed vertex delete
from its list the colours on its new set of release neighbours.

Every witness contains a component that refuses these lists.
Otherwise colour its fixed components separately and use the
release colouring to finish. Each list has size at least the
internal degree. A strict inequality anywhere would let us colour
greedily towards that vertex, leaving it last. Thus in a refusing
component every list is tight. There are no holes and no repeated
release colours at a vertex. See [SinkLists](SinkLists.lean).

Take all refusing components contained in witnesses. If one misses
$B$, its old colouring must clash with a release at some vertex
$v$. Write $p(x)$ for that release. Then

$$
c(v)=c(x),\qquad vx\notin E(G),\qquad vp(x)\in E(G).
$$

In particular $x$ has left and $p(x)$ has entered. Since $v$
occurs in a target witness, projection carries every old neighbour
of $v$ to a new neighbour. The extra neighbour $p(x)$ makes the
increase strict. Thus $v$ was a hole. This is the point where
one uses the witness containing the component. See
[common_paint](SinkWitnesses.lean).

Finally delete one vertex from each chosen component. This hits
every witness, so what remains is colourable. Minimality of $|B|$
gives the bound. See [all_witnesses](SinkCover.lean). $\square$

At $s$ there are no new neighbours. Thus there are exactly $|B|$
such components, with one blank in each. At $t$ each of these
components that acquires a hole must be replaced in the count by
a distinct component with a new clash.

## Passing a single blank

There is a second useful choice of $D$. Suppose the side fails at
every position. Keep all releases and take a smallest $D\subseteq F$
such that $Y_t$ fails at every position. Now we consider only
witnesses inside $Y_t$. For **each** $z\in D$ some position $s$
admits a colouring of $Y_s-z$. At that position every retained
witness contains $z$, hence its whole fixed component $C$ in $G[D]$.
In particular every retained vertex occurs somewhere, as required
by the trimming argument. See [pivot_set](SinkPivot.lean).

Colour $E=Y_s\setminus C$ in any way with four colours. If
$x\to i$ leaves a hole on $C$, the new side still fails without
$C$. The same four-colour test as above applies to $E$ for every
such departure. Here two departures for the same spare force $i$
to miss all of $C$. See [two_openings](SinkTwo.lean).

**Either one fixed deletion still suffices after the exchange,
or $i$ lies in a release four-clique with eight distinct fixed
neighbours, all of colour $c(x)$ in every four-colouring $c$ of
$E$.** In the second case only $x$ can open $C$ for $i$.

Indeed, set $C$ aside. No witness can use it, even after a further
deletion. Leave $i$ blank and keep the colours on $E-x$. If no
fixed deletion works, all four colours must occur around $i$ even
after erasing any one fixed neighbour. Its release neighbours form
a clique of size at most three. A colour absent from that clique
must occur twice on fixed neighbours. With only five places, the
other three colours occur once each, necessarily on releases.
The repeated colour is $c(x)$ by the old hole argument.

Pass the blank to any of the three releases by giving $i$ its
colour. The missing colour stays the same. Repeating the argument
gives two fixed neighbours of this colour at each of the four
releases. Together with their common opposite four the releases
form an eight-clique. An outside vertex sees at most one member
of an eight-clique in the minimum counterexample, so all eight
contacts are distinct. A second departure for $i$ would force
its different colour on one of the same two neighbours of $i$,
a contradiction. See [SinkFour](SinkFour.lean),
[SinkEight](SinkEight.lean) and [Opens.relay](SinkRelay.lean).

## What is missing?

The bound concerns departures that actually open a component
containing a blank. It gives no lower bound on how many such
departures the policy supplies for one spare. Nor does passing
one blank exclude a cycle of transfers. In particular the proof
above does not rule out the eight contacts. The
[book proof](SHUFFLE.md#where-density-still-enters) still uses
critical density. The [dependency audit](CompareAudit.lean)
checks the new lemmas separately.
