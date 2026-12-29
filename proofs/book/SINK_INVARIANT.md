# What moves in a vertex shuffle?

[The shuffle](SHUFFLE.md) · [Static criterion](StaticCores.lean) · [Immediate return](ImmediateReturn.lean) · [Two spares](LocalSix.lean)

Fix the side we are trying to colour. While vertices move in and out,
the fixed vertices stay put. What changes from the point of view of
one fixed vertex?

**It can be short by one neighbour, and no more. The total number
of fixed vertices short by one is constant.** A minimal obstruction
disappears exactly when one of its fixed vertices is short.

There is also a way to dispense with the walk to first return.
Choose a position with the fewest minimal uncolourable supports.
Every swap that destroys one has to create another through the
incoming vertex. The same position works for every such swap.

These statements have different sources. The first uses the
projection and trial properties of the BK shuffle. The second works
for any finite family of forbidden sets.

[Arranging the holes](HOLE_GEOMETRY.md) gives a sufficient condition for
meeting a whole family at once. With the specified local offers, a
forest of overlapping cores can always be hit. The more general
criterion also covers some families with cycles.

[A colour shortage throughout the sink](SINK_PALETTE.md) follows a
maximum partial colouring. Each blank with an offer forces a Hall
shortage at every position against the same fixed colours.

## 1. The conserved quantity

Work under the minimum counterexample hypothesis in a sink of the
selected moves on one side. Write $X_s$ for this side at position
$s$, $F$ for its fixed vertices and $R_s=X_s\setminus F$ for the
releases. Each release has five neighbours on the side.
For $z\in F$ put
$$
d_s(z)=|N(z)\cap X_s|,\qquad M(z)=\max_t d_t(z),
\qquad H_s=\{z\in F:d_s(z)<M(z)\},
$$
where the maximum runs over the sink. Call the members of $H_s$ holes.

Suppose $z$ occurs in a critical witness at $s$. Match a different
position $t$ back to $s$ by [projection](FIXED_SUPPORT.md).
This fixes $F$ pointwise and injects the release neighbours of $z$
at $t$ into those at $s$. Hence $d_s(z)=M(z)$.

When $z$ loses a neighbour $x$, the departing high $x$ uses every
one of its side edges in the witness authorizing the move. Thus $z$
was in that witness. **Every loss starts at the maximum.** A single
exchange costs at most one neighbour, so
$$
d_s(z)+\mathbf 1_{H_s}(z)=M(z).
$$
This is [degree_plus_hole](SinkDegrees.lean).

Projection in both directions gives the same number of releases and
the same number of edges among them. Consequently
$$
\sum_{z\in F}d_s(z)=2e(F)+5|R_s|-2e(R_s)
$$
is constant. So is $|H_s|$. See [holes_card](SinkMass.lean).

In particular, swapping $x$ for $w$ fills precisely the holes at
fixed neighbours of $w$ missed by $x$. The new holes are precisely
the fixed neighbours of $x$ missed by $w$.

## 2. When does an obstruction come back?

Call $D\subseteq F$ a **core at $s$** if $G[R_s\cup D]$ is not
4-colourable but $G[R_s\cup C]$ is 4-colourable whenever $C\subsetneq D$.
Collect the cores that occur anywhere in the sink in a family
$\mathcal D$. For every $D\in\mathcal D$,
$$
D\text{ is a core at }t \quad\Longleftrightarrow\quad D\cap H_t=\varnothing.
$$

To see this, take a position $s$ where $D$ is a core. Every vertex
of $D$ belongs to a witness there, since a witness omitting one
would contradict minimality. Thus all these vertices are at their
maxima. Projection from $t$ to $s$ embeds $G[R_t\cup D]$ as a
spanning subgraph of $G[R_s\cup D]$, fixing $D$. The same projection
works for every subset of $D$, so every proper subset remains
colourable with the releases.

If $D$ misses $H_t$, the edges from $D$ to the releases have the
same count in both positions. The release graphs have the same
edge count too. The embedding is therefore an isomorphism.
This proves the converse and also shows that $\mathcal D$ is an
antichain. See [slice_iso](SinkSlices.lean) and
[catalogue_iff](SinkCores.lean).

It follows that **$X_t$ is 4-colourable exactly when $H_t$ meets
every member of $\mathcal D$**. This is a condition on the entire
family simultaneously.

### What part of this is general?

Here is the argument of §§1–2 without graph colouring. Consider a finite
strongly connected family of graphs on $F\cup R_s$ with $F$ fixed,
and a property of graphs preserved by isomorphisms and taking
subgraphs. A core is a minimal $D\subseteq F$ where the graph on
$D\cup R_s$ fails the property. Assume the following.

1. The graphs induced on $F$ agree and those on the $R_s$ are
   isomorphic. The number of edges between the two parts is constant.
2. Whenever $D$ is a core at $s$, for every $t$ the graph on
   $D\cup R_t$ embeds as a spanning subgraph of the one on
   $D\cup R_s$, fixing $D$.
3. A degree loss at a fixed vertex is at most one per step and
   starts at its maximum.

Then the number of holes is constant, and a core from anywhere
in the family occurs exactly when it misses the holes. The proof
above applies verbatim. For BK the interesting work lies in deriving
(2) and (3) from the trial lemma and the authorization of a departure
by a high. The Lean files prove the graph-colouring case.

## 3. A description without first listing the sink

Even the list of possible obstructions can be specified using static
data. Keep the graph, policy, reference partition, holds and side
fixed. Record three things at a position.

* Its fixed set.
* The vertices here belonging to no singleton exchange domain.
* The number of occupants here of each class of vertices with the
  same two lists of recorded carriers.

These data form the [profile](ShuffleProfile.lean). They agree
throughout the sink. For the second assertion, every departure gives
a domain which persists back around the sink. The third follows
because a swap preserves both lists.

Now collect the cores of **all positions of that profile** in
$\mathcal A$. This definition does not ask whether a position is
reachable. Say $z$ is *exposed* at $s$ if a trial $x\to w$ would
give it a neighbour, so $wz$ is an edge and $xz$ is not. The trial
need not be a move.

**Static criterion.** The family $\mathcal A$ is an antichain.
At any position of the profile its cores are precisely the members
of $\mathcal A$ containing no exposed vertex. In particular
$$
X_s\text{ is 4-colourable}\quad\Longleftrightarrow\quad
\text{the exposed vertices at }s\text{ meet every }D\in\mathcal A.
$$

Here is why two positions need not be joined by a walk. Match
arrivals to absentees with identical records, fixing common vertices.
Every changed vertex has a singleton domain on the side where it
occurs. The two records make each matched pair a trial. Edges
between releases survive the matching, since adjacent releases read
the same opposite carrier. An edge to an unexposed fixed vertex
survives by the definition of exposure. Thus, if $D$ is unexposed
at $s$, a colouring of $R_s\cup D$ pulls back to every position of
the profile. See [static_map](ShuffleProfile.lean).

At a position where $D$ is a core, the trial lemma makes all of
$D$ unexposed. Colourings of proper subsets therefore pull back
everywhere. Conversely, at any unexposed occurrence of $D$, a
colouring would pull back to the original obstruction. This proves
the [criterion](StaticCores.lean).

This describes the colourability and the minimal fixed obstructions
throughout a profile. It does not assert that all positions of the
profile are mutually reachable. Nor does it give an efficient way
to list $\mathcal A$.

## 4. Force an immediate return

Let $\mathcal B$ be any finite family of forbidden sets. Choose an
allowed position $X$ minimizing the number of members of $\mathcal B$
contained in $X$. If $x$ belongs to one of these members and
$X-x+w$ is allowed, some member contained in $X-x+w$ contains $w$.
Otherwise all the new members were already present, and we lost
at least one.

Take $\mathcal B$ to be the inclusion-minimal vertex sets inducing
graphs that need five or more colours. Each such set on our side
supports a critical witness. Its fixed part is a core, by
[fixed-neighbour closure](FixedSupport.lean). Two such supports at
one position with the same fixed part coincide. Conversely each
core supplies such a support by minimizing inside the core together
with the releases. Thus we can equivalently minimize the number of
active cores.

Minimize in the sink. Suppose $W$ is such a minimal support with
an [offer](PrivateSides.lean) at this minimum. Every spare $w$
immediately gives a new minimal support $T$ containing $w$.
Moreover $w$ sees two stationary row mates in $W-x$ and needs four
neighbours in $T$. With just five places, $T$ meets $W-x$.
See [Offer.immediate](ImmediateReturn.lean).

**Consequence.** Choose any two distinct spares. Among the starting
support and two immediate minimal returns, a witness has a proper
four-edge cut or at least six exits. Indeed, if all three avoid
proper four-cuts and have at most five exits, the two returns
satisfy [the replay inequality](COMMON_FIVE.md). Neither can contain
a witness omitting its replacement, by minimality. Apply the
two-direction argument with empty intervening walks. This is
[Offer.local_six](LocalSix.lean).

## 5. A limitation of the counting argument

A transversal of the right size need not be attainable. Here is a
small example for the abstract selection problem. Take three
disjoint fixed four-cliques and three selectors forming a triangle.
Join each selector to every vertex of its own four-clique. Keep any
two selectors. The four holes are the block of the omitted selector,
and the three possible cores are the three fixed blocks. There
are 288 four-element sets meeting all three blocks, but none of the
three attainable sets does. This example allows arbitrary exchanges
and contains five-cliques on the side. It is **not** an example of a
BK sink.

The structural question is which families of cores and simultaneous
deficits the BK hypotheses permit. In particular, the argument in §4
does not produce an eligible offer on a minimal support at the chosen
minimum. Nor does it exclude a proper four-cut or six exits. The
[complete proof](SHUFFLE.md#where-density-still-enters) still uses
critical density.
