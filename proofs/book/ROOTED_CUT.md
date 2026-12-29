# Watch the mate

[The two cuts](SHUFFLE.md) · [Fixed neighbours](FixedTrace.lean) · [The cut at the mate](RootedCut.lean) · [Comparing departures](RIVAL_CUTS.md)

In [Landon Rabern's proof of Proposition 2.2](https://arxiv.org/pdf/1202.5855#page=5)
a vertex leaves a regular component. When another vertex completes
the same remainder, the lost degrees tell us just where it must attach.
For BK a new critical graph may borrow only a little of the remainder.
Why stop the shuffle the first time it does that?

Keep an eye on a single neighbour $y$ of the departing vertex.
We can let the rest of the graph change, even where the old witness was.

## A necessary condition in the original position

Use the [usual departure](PERSISTENCE.md) $x\to w$ in a sink.
Write $X$ for the original side and $W$ for the support of its
5-critical witness. Take a stationary release mate $y$ of $x$.
Suppose $G[W-x]$ is 4-colourable and $w$ has at most three neighbours
there. Keep a set $R$ of row members after the exchange, including
$w$, each with a trial against $x$ and each other than $y$ adjacent
to $y$. One can take just $w$.

In the graph on the fixed vertices of $W$, mark each component
containing a neighbour of $x$ missed by some member of $R$. Write
$M$ for their union.

* Delete $x$ and $M$ from $G[W]$ to obtain $H$.
* Add a vertex $*$ and, for each **original** edge from a release in
  $H$ to $X\setminus W$, join its end in $H$ to $*$. Each release
  has at most one such edge, since it uses at least four of its five
  contacts in $W$.

**Theorem.** Every cut separating $y$ from $*$ has at least two edges.
In particular a single bridge between the mate and all the exits
rules out the departure in a sink, however many exits there are.

Equivalently there are two edge-disjoint paths from $y$ to $*$.
They may share vertices. Lean proves the cut formulation directly
in `Domain.escape_cut`. The path formulation follows by edge Menger.

### Why the fixed neighbours persist

Suppose a fixed vertex $v$ belongs to both the old witness and a
later one. Every old witness neighbour still here belongs to the
later witness, even if other members have moved in the meantime.

Indeed a missed neighbour must be in a counted tree attached to
$v$ by just one edge. Such a tree contains no release, by the
[two-contact lemma](ShoreCapacity.lean). Pull this component back
one move. If it was not a component before, the departing high
touched it. Thus the witness authorising that departure met the
tree away from the high and $v$. Deleting the high and $v$ leaves
that witness connected, since a fixed vertex cannot be in a
separating pair. If $v$ was absent, delete just the high.
The remaining witness therefore lies in the tree, including
the departing high's stationary release mate. Impossible.
Pulling all the way back contradicts the old witness meeting a
counted component after deletion of $v$.
See `fixed_trace` and `fixed_keeps`.

### Proof of the cut

Take **any** $A\subseteq V(H)$ containing $y$. Follow a walk home,
stopping at the first move whose authorising witness $K$ meets
$A$. Until then $A$ stays put. A move disturbing the row would
itself require a witness containing $y$, since a departing high
uses every side edge. So $R$ stays here and $x$ stays across.
In particular we must stop.

No marked vertex is in $K$. The reverse trial excludes each
initial miss, and the preceding observation propagates exclusion
through its fixed component. Write $S=A\cap V(K)$ and
$B=V(K)\setminus(S\cup\{w\})$. The old colouring and the bound on
the contacts of $w$ ensure $B$ is nonempty.

At $v\in S$ the edges into $A$, into $M$, to $w$, and into $B$
together use at most five places if $v$ releases and four if $v$
is fixed. For the latter, all those neighbours belong to $K$ by
fixed persistence and closure at releases, and a fifth contact
would make $v$ release. If $v$ saw $x$, it sees $w$ by the reverse
trial. Thus each edge from $v$ to $B$ costs a place formerly used
by an edge from $v$ to $H-A$ or to $*$. This is
`Domain.guard_bound`. No assumption is made about which vertices
of $H-A$ are still here.

If $w$ is absent, $K$ needs four edges between $S$ and $B$.
Otherwise the cuts at $S$ and $B$ give
$$
8\le 2e_K(S,B)+d_K(w)\le 2e_K(S,B)+5 .
$$
Either way at least two edges cross the original cut at $A$. $\square$

## A second restriction at first contact with the whole remainder

[CommonPiece](CommonPiece.lean) and [BridgeTest](BridgeTest.lean)
concern a different stopping time. This time take the entire old
remainder $A=W-x$ and stop at first contact with it. Put
$S=A\cap V(K)$ as before. For nonempty $D\subseteq S$ let
$$
q(D)=e_G(D,S-D)+|N_G(w)\cap D|.
$$
Choose a smallest nonempty $D$ with $q(D)\le2$, if one exists.
Otherwise use $S$, for which $q(S)\le3$. This $D$ is connected
and has no bridge. Indeed for a split into two nonempty parts
$U,Z$, both have boundary at least three and
$$
q(U)+q(Z)=q(D)+2e_G(U,Z).
$$

The **same** $D$ sends at least two old witness edges to $A-S$
and at least two new witness edges to $B$. For a proper $D$ use
four-edge connectivity in each witness, since $q(D)$ allows for
the common side and either completing vertex by the reverse trial.
For $D=S$ use the two cuts in each witness. The old lost part is
nonempty since $x$ had at least four neighbours and at most three
could survive. The new edges start at distinct old releases.

This gives a second test. After erasing the trial misses one may
keep erasing fixed vertices with a lost neighbour and releases
with two lost neighbours. If no bridgeless piece left contains two
possible exit sources, a return is impossible. The two tests can
use different witnesses and should not be conflated.

## The missing step

Can we choose a departure so that deleting its marked components
leaves the mate separated from $*$ by at most one edge?
The theorem gives a test for a proposed departure. It does not
prove that one passes it, or supply a legal departure in the
first place. The density arguments in the complete proof remain.
