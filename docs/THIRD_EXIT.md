# Four departures force ten boundary edges

A high triangle has nine edges to the lows. We can now beat nine
even when all four departures lead into **one** low component.
The trick is to ask which neighbor must change color before a
blank can arrive.

This also gives a global consequence. From any low start we
can reach **two distinct triangles** admitting four departures.
The earlier [escape theorem](NINTH_CONTACT.md) forced one.

## Statements

Suppose $G$ is a finite simple $K_5$-free vertex-critical graph of
chromatic number five and maximum degree at most five. The highs
(degree five) induce disjoint triangles. The lows have degree
four and may have edges among themselves. Assume **single contact**,
meaning that each outside vertex meets each high triangle at most
once.

Leave one vertex blank in an otherwise proper four-coloring.
Copy the color of a neighbor into the blank and erase the neighbor
if its color occurs only once around the blank. We call this a
slide. Every blank sees all four colors, so at a low blank every
slide is legal.

From a low blank enter a high triangle $Q$ by a specified edge.
Allow any number of slides inside $Q$. Count each possible departure
edge to a low once, **including the return**. Call the entry rich
if there are at least four departures. By single contact these give
at least three different lows besides the starting blank.

* **Local theorem.** Every set $U$ of lows containing all the
  departure vertices of a rich entry has at least ten boundary
  edges. Here the boundary counts all edges with just one end in
  $U$. Only $Q$ needs single contact for this result.
* **Second triangle theorem.** Starting at the low blank of any
  rich entry, ordinary slides can reach a low blank with a rich
  entry at a different triangle. In particular, from every low
  start there are two such triangles, by the escape theorem.

The first assertion also applies to the induced pieces left after
we forbid moves. The second concerns reachability. The two entries
need not be available in the same coloring.

## A compulsory neighbor

Write $f$ for the coloring immediately after entry. As the blank
moves around $Q$, the two colors carried on its colored vertices
stay the same. Call them old, and the other two spare. Every
departure vertex has a spare color in $f$, since its color must
occur only once around the high blank. At each port (vertex of $Q$)
there are at most two departures, of different colors.

After a departure through $u$ to $x$, the blank is at $x$, the
color of $u$ is $f(x)$, and the other two ports have the old colors.
All colors off $Q$ agree with $f$ wherever defined.

Compare this with departure to $y$, after which $u$ has a color
$c\ne f(x)$. In the first coloring there is a unique neighbor $v$
of $x$ with color $c$. By single contact it is outside $Q$.
**Every low path from $y$ to $x$ contains $v$.** Otherwise slide
the blank along that path in the second coloring. At $x$, both
$u$ and $v$ still have color $c$, impossible. This includes the
case $v=y$, when the assertion is automatic. Call $v$ the gate
at $x$ from $y$.

In particular, departures at different ports cannot be adjacent.
Their gate has an old color, whereas both endpoints have spare
colors.

## When three departures meet

Suppose $x,z$ are departures through $u$ and $y$ is a departure
through another port, all in one connected low set $U$. At $x$
the gate from $z$ has color $f(z)$ and the gate from $y$ has an
old color. These gates differ. The same holds at $z$.

A shortest path from $z$ to $x$ meets only one neighbor of $x$,
so it avoids the gate at $x$ from $y$. Likewise it avoids the
gate at $z$ from $y$. Consequently the two gates from $y$ coincide.
Indeed, follow a path from $y$ to $x$ until it hits the first of
them, step to its endpoint and follow the shortest path to the
other endpoint. If the gates differed this would bypass the second.

Write $v$ for the common gate. On the path $z,v,x$ the gate at
$x$ from $z$ must occur. It has a spare color and $v$ does not.
Thus it is $z$ itself. We have a **low triangle** $x,z,v$, and
deleting $v$ cuts $y$ off from both $x$ and $z$.

## The boundary count

Write $b(U)=\sum_{s\in U}(4-d_U(s))$. We use the
[low boundary lemma](LOW_SLIDES.md). A nonempty connected low
set has boundary at least four. Below six it is a singleton or
a four-clique. Below eight it is complete or splits across one
bridge into two pieces, each a singleton or a four-clique.

A low four-clique contains at most one departure. Otherwise two
departures $x,z$ there use the same port $u$. Choose a vertex
of the clique missing $u$, possible since $u$ has only three
outside neighbors. Move the blank there in one slide from $x$.
Its unique external neighbor must supply $f(x)$, the color
missing inside the clique. From $z$ it must supply $f(z)$.
Neither color can come from another port, and off $Q$ the two
colorings agree. This is impossible.

Hence a connected piece with two departures pays at least six.
If $U$ is disconnected and contains at least three departures,
then $b(U)\ge10$. Indeed, three components already pay twelve,
and with two components one of them contains two departures.

Now take four departures in connected $U$. Some two, $x,z$,
use the same port. Both others, $y,r$, use other ports, possibly
the same one. The preceding argument gives a common gate for
$x,z$ from $y$ and one from $r$. These are the same vertex $v$.
Otherwise the edge $xz$ lies in two low triangles, and Gallai's
no-diamond lemma completes a low four-clique containing $x,z$.

Remove $v$, take the component of $x,z$, then put $v$ back on
**both** sides of the cut. Call the side containing $x,z$ set $A$
and the side containing $y,r$ set $B$. Both are connected and

$$b(A)+b(B)=b(U)+4.$$

We have $b(A)\ge6$. In $B$ the vertex $v$ has degree at most two,
since it sees $x,z$ on the other side. It cannot see both $y,r$.
Otherwise, slide the blank from $x$ to $v$. The neighbors $z,y,r$
still carry just two spare colors between them.

If $b(B)<8$, the complete case would give both adjacencies. In the
bridge case each piece must contain one of $y,r$. The piece
containing $v$ cannot be a singleton since $v$ is distinct from
both departures. Nor can it be a four-clique since $d_B(v)\le2$.
Thus $b(B)\ge8$ and $b(U)\ge6+8-4=10$.

## Protecting the first claim

Start at a low blank with a rich entry at $Q$. Call a triangle
quiet if every entry reachable by ordinary slides is thin (only
three departures). Impose the [forbidden moves](NINTH_CONTACT.md#the-restricted-search)
only at quiet triangles. Let $S$ consist of lows that can become
blank under these restrictions. Count a triangle as active if a
high of it can become blank in the restricted search.

Let $a$ count the active quiet triangles and $t$ the other active
triangles. The previous argument gives disjoint claims worth at
least eight per quiet triangle, at a cost of at most seven each.
Each other triangle costs at most its nine contacts.

The initial slide into $Q$ is allowed. A mark at the initial
blank would make it see one of two swappable ports, hence both,
contrary to single contact. The restrictions apply only at lows,
so all the departures from this entry belong to $S$. Reserve
their entire components in $G[S]$. The local theorem gives at
least ten units here, since no edge of $G[S]$ leaves the reserve.

No quiet claim meets this reserve. The initial slide, internal
slides and departure avoid every quiet triangle. The swap on
a marked port there survives the whole run and any subsequent
low path. Reaching the marked exit would again force the blank
to see both swappable ports.

Consequently

$$8a+10\le b(S)\le 7a+9t.$$

In particular $t\ge2$. Since $Q$ is one of these triangles,
some other triangle admits a reachable rich entry.

## What remains

The ten units include the return component. A second rich entry
can reuse that component or others in the first reserve. The
argument gives no right to count ten twice. Also, with repeated
contacts two departure edges can have the same low end and the
[wall](TRIANGLE_SLIDES.md#the-blank-lemma) remains possible.
The full triangle case of Conjecture 12.1 is open.

## Lean

Run `lake env bash verify-third.sh --replay` in `proofs/bk9-core`.
The [audit](../proofs/bk9-core/verify-third.sh) builds in a fresh
directory and exports the statements for three proof checkers.

* [TriGate](../proofs/bk9-core/TriGate.lean) proves the gate and low triangle lemmas.
* [TriBill](../proofs/bk9-core/TriBill.lean), [TriCut](../proofs/bk9-core/TriCut.lean) and [TriTen](../proofs/bk9-core/TriTen.lean) prove the local theorem (`ten`).
* [TriReserve](../proofs/bk9-core/TriReserve.lean) and [TriSecond](../proofs/bk9-core/TriSecond.lean) prove `StartAt.balance`, `second` and `twoRich`.
