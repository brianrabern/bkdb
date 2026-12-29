# Two arrows with a common head

**Hand proof.** This extends the [checked path argument](OPEN_FIVES.md).
The fork exchange and the resulting cycle theorem below have not yet
been checked in Lean.

Write $xy$ for a row with two entries. Our new choice of arrows is
$$
x\to z\gets y\qquad\text{or}\qquad x\to w\gets y,
$$
where $xy,zw$ are disjoint rows. Either choice rules out a common
palette of size two. A repeated colour at either row also works.

**Claim.** We may mix these choices with the paths in the lemma of
[Colour the return](OPEN_FIVES.md). We still only need the fixed
inequalities to be free of five-cliques.

## What can replace a five?

Minimise the number of fives as before. Suppose an arrow of a fork
belongs to a five $W$. Say $x,z$ are in $W$. Change the common head
from $z$ to $w$. The edge $xz$ disappears since each pair in $W$
had exactly one arrow and the new edges cannot restore $xz$.
By minimality some new five $B$ appears.

**One tail in the five.** Suppose $y$ is outside $W$. At most one
arrow now leaves $W$. Thus $B$ misses $W$ and uses $yw$.
As in the path proof, in the original orientation $W\cup B$ is
closed. Give $x,z$ colour zero in $W$ and $y,w$ colour zero in $B$,
using $1,2,3$ on the other vertices of each. The row $xy$ has a repeat.

**Both tails in the five.** Here $B$ meets $W$, and $w$ lies outside
$W$ since otherwise $W$ would still be closed. Write $k=|B\cap W|$.
At least $2k-\binom{k}{2}$ arrows must leave $W$ from this intersection.
The only two possibilities for those arrows are $xw,yw$, so both
tails belong to the intersection and $k=4$. The vertex that dropped
out must be $z$, since $xz$ is gone. Thus
$$
B=(W-z)+w.
$$
In particular $w$ points to the two vertices of the intersection
other than $x,y$, since $x,y$ point to it in the new orientation.
Its own arrows did not change.

Return to the original orientation. Colour $W$ with $x,z$ zero and
the others $1,2,3$. Give $w$ colour zero too. This respects every
other arrow and gives a repeat in $zw$. Once again the union is closed.

These repairs fit the maximal closed set argument without change.
For clarity, suppose $W$ misses a previously coloured closed set $A$.
The other tail $y$ cannot lie in $A$, since it points to $z$.
The switch leaves $A$ closed. The new five misses $A$ since it
contains at least one of the changed tails. So we can adjoin the
whole repair. Colour the rest by the [extension lemma](ClosedArrows.lean).

## Three rows

Consider a graph of maximum degree five whose highs induce disjoint
cliques of order at most three. Allow each low component to be any
one of the following.

* A component passing the [agreement test](OPEN_FIVES.md) with $m=3$.
* A component with three two-entry rows in the interior of one
  two-connected set. The three lows are distinct and their rows
  are not all identical.

**Theorem.** The graph is four-colourable.

We explain how to spend the six contacts of three rows. In a blockage
the rows show the same two distinct colours. If two different rows
meet, call them $ab,ac$. Thus $b,c$ agree.

* If the third row meets $b$ or $c$, there are three contacts at $b,c$
  together. This pays for an agreement request.
* If it is $ad$ with $d$ new, use the agreement of $b,c,d$.
* Otherwise we have $ab,ac,de$. Divide the six occurrences into
  $aad$ and $bce$.

If no two different rows meet, either all three are disjoint or we
have $ab,ab,cd$. In the latter case use $aac$ and $bbd$.
In the former use any division into threes.

Each group asks for one outgoing place. Pay a third at each occurrence.
The two groups have disjoint sets of vertices, so we get different
tails. The rest is precisely the old [Hall calculation](MixedHall.lean)
with one request per group and no discard bin. Only the old edges
and agreement requests can be fixed inequalities. Their fractional
loads on a five rule out a fixed five just as before.

If the two tails occur together in a row, there is another row
disjoint from that row in each of the three displayed cases. Use the
fork. Otherwise take a row containing each tail and use the path.
The two other entries may coincide. A proper path excludes the
middle colour from the opposite row. The closed repair gives a
repeat in that row. This finishes the proof.

In particular the argument works for cycles with at least three high
contacts, mixed with trees of fours having at least two contacts.
It allows isolated highs, high edges and high triangles at the same
time. In a critical core with at least three highs, deleting two
contacts cannot separate a low component, so the contact assumptions
are automatic. Low edges with three entries per row and general low
block trees still stand between this argument and the [cut problem](CUTS.md).
