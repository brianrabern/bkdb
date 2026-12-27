# Two singleton ports revisited

The [growth lemma](TRIANGLE_GROWTH.md) already excludes a lone
$2,1,1$ selector at every order. In fact we can add arbitrarily
many labels with a short port if the full extras have a common
color. Choose that target and grow the cut.

What if there are **two full extras as well**? In the simultaneous
three-board model with at least four distinct demand guards per
target, let the further selector have four uses on ports $2,1,1$.
We obtain a clear cut at some target, at every finite order, in
each of the following cases.

* The four-use selector is monochromatic.
* The two full extras are monochromatic and the four-use selector
  uses two colors.
* The full extras have palettes $\{0\},\{1,2\}$ and the four-use
  selector uses just colors 1 and 2.

The last two cases also allow a three-color selector if the two
singleton ports have different colors and, in the last case, those
colors are 1 and 2.

These cases include both possibilities for the double port, a path or
two disjoint edges. The proof uses a new one-board bound. Its local
argument is structural. The final three-board application uses the
[earlier projection tests](TRIANGLE_FAMILY.md#5-separating-the-projections).

There is a second consequence for any number of monochromatic
extras. With $N$ ordinary guards and $e$ monochromatic extras a trap
requires **$N\le3e$**. In particular three full monochromatic extras
cannot suffice.

## 1. A bound on a monochromatic board

Here we keep the assumption of at least four distinct demands.
Each background label has just one color, which can differ
between labels. Call the two active colors $x,y$. There are at most
two incidences at each vertex in each color. Count all ports before
making choices. Assume a trap. Every guard port gives a path and
each initial path cut has a unique background blocker, by the
[monochromatic board lemma](TRIANGLE_MONO.md#2-five-incidences-suffice).

Fix a background label $X$ of color $x$. A *client* is a path $dmt$
of a demand guard such that $X$ blocks the cut around $d,m,t$. It
ends in color $y$, and $X$ meets both $m$ and $t$. A *pair* for
the bonus consists of two clients of the same guard, both of colors
$x,y$ in that order, with a common tip. Write $f$ for clients and
$d_X$ for such pairs. We prove

$$f+d_X\le3,\qquad f+d_X\le2\quad\text{if }X\text{ has at most four edges}.$$

This improves the [edge-end count](TRIANGLE_FAMILY.md) on this
kind of board. It allows arbitrarily many other background labels.

### When a middle is a tip

There is a correction to the original proof here. Following an
edge out of the middle can require following a second edge as well.
The [two-port argument](TRIANGLE_FOURTH.md#3-when-a-middle-is-a-tip)
gives exactly what we need. If the tip of a path is the middle of
another, their common blocker has just those two clients. The
incoming path is unmixed, so there is no bonus for the pair.
This proves both bounds for that label. For all other labels, none
of their clients' middles is a tip, or conversely. Different
middles are distinct and no three tips coincide by the two-use
bound and the opposite-color rule. In applying the bonus argument
to an ordinary guard receiving on both boards, all its paths
are mixed, so no such coincidence occurs within that guard.

## 2. Following one edge

Select a collection of clients of $X$. Call their middles and tips
occupied. A tip occurs at most twice. Count the number of ends of
$X$ at a vertex as its $X$-degree.

**One-edge test.** Start at one selected path. Suppose that after
accounting for $X$, the path and any selected partner at its tip,
at most one spare incidence remains across the middle and tip.
Use a port meeting the path just once, and follow its edge to $w$.
If the other edge misses $w$, then $w$ cannot be occupied.

Indeed include $w$. A further background label has at most one
incidence of its color there, since at least one slot of each color
is used by $X$ and a client. At the old vertices it has at most
one more. A demand blocker cannot use the old middle. It needs
one tip at the old tip and two different paths at $w$, hence two
tips there. This guard owns a selected client ending at $w$.

* If $w$ has $X$-degree one, that client's middle has two $X$
  contacts, both on the other ports. Add this middle and the
  blocking demand. The middle is full, the old pair has at most one
  spare incidence and $w$ has at most one.
* If $w$ has $X$-degree two, both tips there need $X$. Add the
  blocking demand and a middle avoiding the unused edge of the
  chosen port. If both middles meet that edge, it joins them.
  Include both. In this last case each middle needs two $X$
  contacts, since the edge joining them repeats a port already at
  $w$. In either case $w$ is full and at most one new slot remains.

Both cuts are clear. We used at most two demands. Here and below
a single vertex with three available slots cannot block on its
own. A background label has at most two contacts there, and
three guard ports would have to be three tips.

### Pay three ends per client

For this argument take either three clients of a label with at
most four edges or four clients of a label with at most six edges.
Group them by tip. A singleton group occupies at least three ends.
Here are all the possibilities for a double group.

1. **The tip has $X$-degree one.** Both middles then have
   $X$-degree two. Each of the two ports missing the tip must
   meet both middles. If one joins them by an edge or through
   a common neighbor, include both paths and the connection.
   Only one old slot remains, of color $x$. A common neighbor
   has no $x$ slot and at most two of the other color. No demand
   can block by overlap. Otherwise use the one-edge test at
   both middles on either of these disjoint ports. Its two far
   vertices cannot be occupied, so there is no third client.
   This version also covers a two-edge path out of the tip.
2. **Both middles have $X$-degree one.** The two edges at the
   tip use different ports. Both middles need the remaining port
   $C$. An edge joining them clears the cut with both clients
   inside. Otherwise the two $C$ edges run to distinct unoccupied
   ends or to one common vertex. In the distinct case apply the
   one-edge test at each middle. No third client could meet $C$.
   In the common case any other selected client needs the common
   vertex. For four selected clients it must therefore carry two
   tips. Put the original two paths and this vertex inside,
   choosing $C$. A possible blocker at the new vertex must be a
   demand guard. The old middles cannot contribute to it. Only
   two contacts are available there. A background blocker can
   use only the two old spare slots. For three selected clients
   and at most four edges the other two ports are single edges
   at the original tip. The third client's middle would have to
   meet both of them, leaving no further room there. This last
   case is excluded by the argument immediately below.
3. **One middle has degree one and the other two.** The group
   occupies five ends. The port $C$ at the first middle must
   also hit the second, since the tip uses the other two ports.
   There is a free end on $C$. To see this, follow the edge at
   the first middle. If it goes straight to the second, the
   other edge has to leave the second, as otherwise the two paths
   already clear the cut. If both go to the same far vertex, or
   if the edges form the path just described, put both clients
   and the far vertex inside. If occupied, this vertex contributes
   at most one slot per color to a background blocker and cannot
   block alone. Only one old spare slot remains, at a middle.
   In the remaining case apply the one-edge test at the first
   middle.
4. **Both middles and the tip have degree two.** The six ends
   are already present.

A free end paid in case 3 is on an edge from the group to an
unoccupied vertex, so cannot be paid by another group.

### The common far vertex in case 2

We give the argument even for six edges, since it is needed for
the bonus. Let $m,m'$ be the middles, $t$ their tip and $w$ the
common far vertex on $C$. A third client needs $w$.
If it uses $w$ as its middle, include
both original paths and $w$ using $C$. The middle is full, and
its two path incidences use only one port. This clears the cut.
Thus a third client has tip $w$ and a full
middle $q$ using the other two ports. With both original paths and
$w$ inside, a blocker needs the three spare $y$ contacts at
$m,m',w$ on three distinct ports. No demand blocker can use the
middles. Thus one background label $Y$ has these contacts.

Use one of the other ports of $X$ at $t$, with edge $ta$.
That port must also meet $q$. If $a=q$ the cut from the first
path through this edge is clear apart from a possible contact
of the partner guard at $t$, which is insufficient. Otherwise
the second edge of this port meets $q$. If it meets $a$ too, include
$q$ as well. The only possible old demand contact is at $t$. With the two original
paths from the same guard there is no such old demand contact.
For the four-edge case the port is a singleton so necessarily
$a=q$.

For the bonus we only need the same-guard case. Try the edge
$ta$ first with $m$, then with $m'$. Only $Y$ can block, with
two contacts at $a$ and the old contact at the indicated middle.
Those old contacts must use the same port, a contradiction.
Thus a bonus pair has no third client.

## 3. Four clients cannot fit

The count already excludes three clients on four edges. Four clients
on six edges require equality. A singleton group uses exactly three
ends. A double group either occupies six ends or occupies five
with its sixth end free on $C$.

First consider a port meeting a double group only once. This contact
must be at the shared tip. Its far end must be occupied, since the
only paid free end of this group could be on $C$ at a middle. By
the one-edge test the far vertex has to meet the same port twice.
It cannot belong to a singleton group, which uses three different
ports. Thus there are two double groups. Exactly three of the four
ends of this port are assigned to the second group.

This is impossible. If the repeated vertex is its tip then both
middles have to cover the other two ports, using only those ports,
so only two ends are assigned here. If it is a middle then the
tip must cover the other two ports and the other middle must use
this one. Either it uses this port twice or it has degree one
and the free end in case 3 is on this port. In both cases all
four ends are assigned here.

Case 3 necessarily has a port meeting the group only once, since
the group occupies five ends. Thus double groups occupy six ends,
two on each port. An edge internal to the group clears the cut
around both clients. Otherwise choose one client in the group.
Some port meets this path just once since there are only four
contacts. Its far vertex is occupied. If the second edge of the
port also meets that vertex, include both paths and the vertex,
which cannot block alone. Otherwise use the one-edge test.

Only singleton groups remain. Every end is occupied and no
vertex meets a port twice. The one-edge test excludes a middle
of $X$-degree two. Hence each middle has degree one and its tip
degree two. No tip can have a further guard contact. A further
tip would also need $X$, and its distinct middle would require
another occupied vertex. Here the four selected middles and
tips already account for every edge end.

Follow any $X$ edge from one client to the next. A demand guard
cannot block since only the new vertex is available to it.
A background blocker must take all three spare contacts, one at
each old vertex and one at the new vertex. Follow the same edge
back from the other client. The common contacts force the same
label. Put both paths inside. The $X$ edge is internal and its
port misses the union elsewhere. The new label has four contacts
on three ports. The two vertices of each client have distinct
ports. Each reached vertex has the port missing from the
opposite client. So the two vertices **not** on the traversed
edge share the third port.

This repeated port needs two disjoint edges. An internal edge
or a path through one new vertex would clear the union. At each
of the reached vertices, by contrast, the port with just one
contact has to continue for a second edge. Otherwise add just
the far vertex, which cannot block alone. Now traverse an edge
of $X$ incident to either of the two vertices of the repeated
port. The blocker is the same since the two old slots of the
client determine it. That port would have to continue, contradicting
disjointness. This finishes the proof of $f\le3$.

## 4. Two singletons prohibit the bonus

Suppose a bonus pair exists on four edges. Its middles $m_0,m_1$
each need one edge of $X$ on the same port, and those edges
cannot join the middles. The two ports at the common tip are
therefore singletons $ta_0,ta_1$. For each $i,j$ try the cut
containing the demand, its path through $m_i$ and $a_j$.
Neither middle can be a tip by the two-port argument. The guard
itself is retired and a new vertex cannot block alone.

Here is the general step behind these four trials. There are
two choices of a left vertex and two choices of a right vertex.
Only the chosen two vertices have room for live labels.

* The chosen left vertex has at most one free slot, of color $y$.
* The right vertex has room for two contacts of color $y$ and at
  most one of color $x$. If the right vertices coincide, both
  $x$ contacts have already been taken.
* Earlier vertices in the union of all four trials are full.
  Outside the current cut any unused earlier vertex has at least
  three retired incidences. Only the other right vertex can have
  room for a live middle. We can take the union of the two left
  choices with the right choice fixed, and conversely. Earlier
  chosen edges still avoid such a union.

Initially the left vertices are the two middles and the right
vertices are the two singleton neighbors. The retired labels are
the original guard and $X$. The common tip is full.

**Why a demand cannot intervene.** The sole spare contact on
the left might eventually be a demand tip. If a demand guard
blocks, there are at most four live incidences inside. Include
its demand and try a path meeting the inside at just its tip.
If both vertices of a path were already inside, adding just the
demand would clear the cut. Thus there are at least two such
paths, since a middle costs two.
At most one outside middle to be added can disturb a retired
port. Indeed only the other right vertex can carry one, and
two coincident middles there would need four free incidences.
If the guard spends four incidences, the new middle has at
most two left and the cut is clear.

Otherwise all three contacts are tips. At least two trials
are available. If all three are available, use the
[three-trial overlap](TRIANGLE_GROWTH.md#the-overlap). Otherwise
the third middle occupies two slots at the other right vertex.
The two trials must both need the one old contact and both
free slots at their new middles. Thus those middles are distinct
and the same blocker must meet both on each of its two missing
ports. It is a background label. A joining edge clears the cut.
For a joining path add the two middles and its intervening vertex,
which has at most two free slots. For two disjoint edges add one
middle and its neighbor. We may choose the edge avoiding the
other right vertex. The intervening vertex of a joining path
cannot be that vertex since the third middle is already there.
Thus only the new neighbor could block in the disjoint case,
which is impossible.

**Four trials force one label.** A background blocker needs
the old $y$ slot and both new $y$ slots. The first identifies
it along a row of trials and the latter two down a column. So
one label blocks all four. Its two contacts at each right
vertex leave the same third port for both left vertices. A
joining edge clears the union of the two left choices. Otherwise
the third port has two edges to fresh vertices. Neither can
return to the old vertices, whose slots of this color are
accounted for. Use either edge and include its far end, keeping
the unused edge outside. If both go to the same vertex take
both left choices together.

Retire the blocker. The previous right vertices become the new
left vertices, and the fresh ends the new right vertices. The
colors interchange. The two independent choices and their unions
are preserved because the new chosen port consists of exactly
the two matching edges, or both are included together. If the
previous right vertices coincide there is no old free slot
for the next step. A blocker at a new vertex alone is impossible.
Otherwise the same four trials recur with one fewer live label,
contrary to finiteness.

## 5. Adding the four-use selector to two full extras

Use the notation of [the family calculation](TRIANGLE_FAMILY.md#5-separating-the-projections).
The full extras have disjoint palettes by growth. Write $Z$ for
the four-use extra. In the monochromatic case each full label
can take at most three units per surviving board and $Z$ at most
two, including bonuses. The [count of second clients](TRIANGLE_MONO.md#1-counting-a-second-client)
for $N\ge12$ guards would therefore give $2N\le6+6+4$.
More generally each monochromatic label survives on at most two
boards and takes at most six units altogether. The same count
gives $2N\le6e$ for any number $e$ of monochromatic extras.

For the other cases number the boards so that all background
labels are monochromatic on boards 1 and 2. Write $a\ge4$ for
the number of ordinary guards on board 0 and $n\ge8$ for the
sum on the other two. A two-color $Z$ here uses colors 1 and 2.
It has at most three edges left on either good board and can
have all three ports present on at most one. Such a projection
takes at most one client by the [three-singleton test](TRIANGLE_MONO.md#5-one-monochromatic-extra-and-one-mixed-extra).
No bonus is possible there. If the two singleton colors are
distinct and the double also uses the third color, both good
boards lose a singleton. Board 0 has at most three edges left
on $Z$, so all the same upper bounds apply.

**Splits on board 0.** The other two boards have path guards.
Consequently their projections on board 0 are monochromatic and
connected on each port. As in the [split reduction](TRIANGLE_GROWTH.md#3-disjoint-edges),
some split, if present, has a background support. Take a full
mixed support first if one exists. Otherwise, if $Z$ supports
it, suppress the support using a singleton. Use the color of the
chosen singleton on the replacement edge. At its new endpoint
we have vacated just this slot. At the demand the first colors
may now differ from the original ones. They play no role in the
board-0 client tests, which use only the slots at middles and
tips. Continue counting the original projections on boards 1
and 2. They receive at most two clients per original guard
by the proper projection bound even for split guards.

There is one bookkeeping point in this suppression. An original
split guard might take both clients on one good board, and so
might have to pay one common-tip bonus in addition. There are at
most two such guards. Indeed $Z$ can support at most one split.
To support two, its singleton edges would have to join the two
support vertices. Put those vertices and their originating demands
inside and use a singleton, giving a clear cut. If there are $s$
splits in all, the other supports are distinct guards with at
least two splits each by the split argument. Thus $2(s-1)\le s$.
When $Z$ is suppressed, use two of its now unused three board-0
units for these possible bonuses. When a full mixed support is
used instead the next argument settles the board directly.

The only other possible support is a full mixed extra. Apply
the [two-vertex deletion](TRIANGLE_MIXED.md#1-three-demands-and-two-removed-vertices).
At least three demands remain. Every surviving background label
has a short port. The only potential disjoint background port
is the double of $Z$. The three-demand proof still works. Indeed
suppress any remaining split supported by a short background
label, as in the original lemma. In the path proof a demand blocker
with five live incidences would require the label $K$ of
[the two trials](TRIANGLE_FAMILY.md#1-when-another-demand-intervenes)
to have a disjoint port and another two-edge port. Both missing
ports hit both middles and a singleton joining them clears the cut.
This is impossible here. So the cut grows through short ports
alone until it clears, a contradiction.

We can now count on path boards. As in the family calculation, the
ordinary guards on board 0 receive at most $2a$ clients in all.
The others receive at most $n$ plus the double receipts on board 0
and the common-tip bonuses on the good boards. The former go into
the board-0 family count. The latter are included in the good-board
bounds above. Hence after subtracting $2a+n$ from $3(a+n)$ we need
at least $a+2n$ units.

* **One full mixed extra.** Its palette is $\{1,2\}$. Its
  contribution on board 0 is at most five and on the other
  boards at most three including a possible bonus, by the
  proper projection bound. The full monochromatic extra takes
  at most six. If $Z$ survives on board 0, it contributes at
  most three there by the family bound and at most two elsewhere.
  If absent on board 0 it contributes at most four elsewhere.
  This gives $20\le a+2n\le5+3+6+5=19$.
* **Two full monochromatic extras and two-color $Z$.** Let $b$
  be the number of full extras surviving on board 0. Include
  them both when present in the board-0 family count. Their
  total there is at most $5b$ and there are $4-b$ surviving
  full projections on the other two boards. Thus
  $$a+2n\le5b+3(4-b)+3+1=16+2b.$$
  Only $b=2,a=4,n=8$ could work. Count just the $3n$ good-board
  paths. Each of their ordinary guards receives at most one
  on the other good board, so $3n\le n+2a+3(4-b)+1$, giving
  $24\le23$.

The cases in the introduction follow. This leaves, in particular,
a full pair of palettes $\{0\},\{1,2\}$ when $Z$ mixes 0 with
another color, and some three-color patterns, for instance a
repeated singleton color with the other two colors on the double.
The general independent selector problem remains open.

[Replaying a path](TRIANGLE_REPLAY.md) now settles all these
four-use patterns by working on a single board. It does not use
the projection computations.

## 6. What is formalized

[TripleFour.lean](../proofs/bk9-core/TripleFour.lean) proves the
short-label corollary on the marked boards, the local incidence
inequalities, the common blocker and finite descent for the four
trials, and the load and three-board counts. The descent uses
the hypothesis that each common blocker gives either the joined
cut or a new trial configuration on fewer labels. The construction
of these trials, the path and edge arguments supplying the counts,
and the assembly from the boards are on paper. The three-board
application also inherits earlier local projection computations.

    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleGrowth TripleFour; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
