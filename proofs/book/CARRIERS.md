# Reading the labels from one partition

The key observation is that a four can change its occupants and still
be recognized. For an extendible four-clique $Q$ put

$$D(Q)=Q\cup\{v: v\text{ is adjacent to every member of }Q\}.$$

If $Q$ lies on the five-clique-free side $Y$, then **$D(Q)\cap Y=Q$**.
Thus on a given side the represented sets form an antichain. Inclusion
would give inclusion of the fours, hence equality. Each occupant sees
the entire set except itself. The bound on sets with three universal
vertices gives $5\le |D(Q)|\le 8$. See [Carriers](Carriers.lean).

## Fix the records once

Start with any filled primary minimum. Record the side and carrier of
each extendible four, with one omission rule fixed at the start. Omit
a set of size five if it fits in eight vertices together with a
six-clique carrier represented on the other side of the starting
partition. All such sixes are recorded.

Keep the recorded clique carriers of the starting partition. Among
the resulting filled primary minima choose a reference partition
maximizing the number of pairs $(Y,S)$ for which $S$ contains a
recorded carrier on side $Y$. Here $Y$ denotes the side designation,
which stays fixed as the occupants change. Keep all filled primary
minima with this same set of pairs. Its minimal sets on each side
recover exactly the records by the antichain observation.
[The maximum exists](RegisterFour.lean), and the
[omission rule](EightPlaces.lean) still has its supporting sixes.

Write $X$ for the side releasing $x$ and $Y$ for the other side.
A release means deleting $x$ lowers the primary cost on $X$ by five.
Its neighbours in $Y$ form a four-clique $Q$. Say $x$ is **clear**
if it belongs to no recorded four on $X$. A member of a five is
**permitted** if every outsider seeing the other four sees it too.
A release is **mobile** if $x$ is clear, $D(Q)$ is recorded on $Y$,
and $x$ is permitted in $Q+x$.

A trial replaces $w\in Q$ by $x$ and moves $w$ to $X-x$. It requires
that $X-x+w$ be five-clique-free, $w$ be permitted in $Q+x$, and the
new carrier be marked by the rule. For clear $x$ the trial stays in
the family. Indeed no recorded four on $X$ breaks, and by rigidity
the only four on $Y$ that can break is $Q$. Its replacement has
carrier contained in $D(Q)$ by permission, with equality if $D(Q)$
was a clique. Thus all previously counted pairs survive, and the
maximum forces equality. In particular $x$, now an occupant, sees
all of $D(Q)-x$.

## Read the name and the partners

Look for the unique recorded side and carrier containing a given
vertex in the reference partition. If found, name it by the **opposite**
side and that carrier. At every mobile release of $x$ the name is
$(X,D(Q))$. Clearance excludes a record on $X$. On $Y$ any record
containing $x$ must use its four neighbours. This proves
[read_name](ReadFour.lean) even when the occupants in the reference
partition are different.

Use the following rule to put a named vertex $v$ in its row.

* It sees every other vertex of its carrier.
* It is permitted in some five-clique inside that carrier containing it.

This test uses just the graph and the reference partition.
[mobile_iff](EightPlaces.lean) proves that at a release on $X$,
mobility is equivalent to belonging to a row named with side $X$.
At a mobile release the **permitted trials are exactly the row
members in $Q$**. Here is the proof of [trial_iff](SameLabel.lean).

1. A row member $w$ in $Q$ has the same name as $x$. Its witnessing
   five and $Q+x$ together form a clique since all of $Q+x$ see the
   carrier. Permission transfers to $Q+x$.
2. Suppose a four $R$ in $X-x$ blocks insertion of $w$. A record for
   $R$ gives $w$ a second name. If omitted, $D(R)$ fits in eight
   vertices with a recorded carrier $E$ on $Y$. The disjoint fours
   $R$ and $E\cap Y$ already use all eight places. Thus $w\in E$,
   forcing $E=D(Q)$ by uniqueness. Now $x\in E\cap X$ forces
   $x\in R$, impossible.
3. Conversely a trial makes $w$ a mobile release in the resulting
   partition. A new recorded four on $X$ through $w$ would have had
   $x$ as an occupant before the exchange. Reversing the exchange
   gives the permission test on the same five. Hence $w$ passes the
   reference test.

The same eight places settle the singleton case of
[System.Labels](CarrierLabels.lean). Suppose a five $F$ through $x$
meets $Y$ only in $u$. By clearance $F-u$ is omitted. Its opposite
recorded four contains $u$, so it meets $Q$ and by rigidity is $Q$.
Thus $D(Q)-F\subseteq Q-u$. This proves the bound of three without
a special-pair classification. All six label laws hold under further
restrictions of the family, including any holds.

## Counting large carriers

For $|D(Q)|\ge7$, every $w\in Q$ passes the insertion test. Otherwise
a blocking five through $w$ meets the carrier again at some $z$ by
degree nine. The five meets the six-clique $Q+x+z$ in exactly $w,z$.
The [shared-edge lemma](../bk9-core/Proof/Partition/WingRows.lean)
makes them twins. Any further carrier vertex now extends the six to
a seven through $x$, where the large-clique insertion lemma applies.

At most one member of $Q+x$ can fail permission. At order eight even
one forbidden $w\in Q$ would give an extra vertex outside the carrier
seeing $Q-w$. That makes three universal vertices on nine vertices.
Consequently there are **at least three trials at order seven and all
four at order eight**, enough for the initial count without vacancy
routes. See [SevenOrMore](SevenOrMore.lean) and
[CanonicalRows](CanonicalRows.lean).

## Boundary of the result

**Update.** [Count the vacancy twice](VACANCY.md) proves the supply
at orders five and six with a uniform score and shows that clearance
implies mobility at every release. The hypotheses below describe the
earlier `NamedInput` route. See [`SuppliedInput`](Supplied.lean) for
the current reduction.

[NamedFrame](NamedFrame.lean) proves `ThreeEdges.from_named` conditional
on `NamedInput`. It builds the labels and the free partner tests.
The reference is chosen by a finite maximum. No uniqueness of the
maximizing partition is claimed.

* A division still chooses a bit for row members of sixes and groups
  the vertices outside the rows. It must give the required exchanges
  for simultaneous nonmobile and adjacent releases on an edge in no
  five. For a clear nonmobile release, **every** insertion fails by
  [mobile_of_insertion](EightPlaces.lean). Indeed the eight places
  force both carriers to be marked, and if $x$ fails permission all
  four other departures are permitted. One insertion would give a
  trial, forcing mobility.
* The earlier construction requires [vacancy routes](SUPPLY.md) at orders five and six.
  In particular one must justify the inequality for fixed occupants
  in `OpenRow`. A vertex missing one member of $Q$ lies outside
  $D(Q)$, so counting it as a spare member of that carrier would be
  invalid.
* The selected family still needs the sink positions, trials and
  walks in `Actions`. The initial trial count precedes the holds and
  by itself gives no such conclusion in a sink.

The [unconditional Lean proof](../bk9-core/AllDegrees.lean) is separate.
