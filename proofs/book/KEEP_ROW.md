# When must every witness keep the four?

[Two lost blanks](TWO_BLANKS.md) · [The shuffle](SHUFFLE_TALK.md) · [Lean conclusion](SinkKeepRow.lean)

Suppose the two blanks go together. We get a four-clique $Q$ of
releases with a useful property. Leaving **any** member blank
suffices to colour the retained graph. So every critical witness
in it contains all four.

What can a move in a different row do to this property?

**If even one witness can omit even one of the four after the move,
the newcomer must see all four colours in the old colouring after
we set aside the departing vertex, the four, and all eight fixed
components attached to them.**

This is [PairRow.rainbow](SinkKeepRow.lean). In particular, if the
newcomer sees two vertices of those components, every witness still
contains all four. The newcomer has only five neighbours on its new side. As throughout,
the move must stay in the selected sink.

## A test at any distance

Use the retained fixed set $D$ of [the two-blank argument](TWO_BLANKS.md).
On the retained side $Y_t=D\cup R_t$ no single fixed deletion
suffices, anywhere in the sink. A witness here is a 5-critical
subgraph contained in $Y_t$. Keep the same four occupants $Q$
at the two positions we compare. There is no condition on intermediate
positions.

Each $x\in Q$ has two fixed neighbours. These eight contacts lie
in eight distinct components of $G[D]$. Write $U$ for the union of these components.
At the starting position we have a colouring $c$ of $Y_s-Q$ with
all contacts of colour $a$. Keep just its restriction to $U$.

At the new position write $H=Y_t-Q$ and $E=H-U$. Take **any**
four-colouring $d$ of $E$. A clash is an edge $vy$ with $v\in U$,
$y\in E$ and $c(v)=d(y)$. Let $S$ be the set of exterior ends $y$
of clashes.

**Theorem.** If some witness at $t$ omits a member of $Q$, then

$$
|S|+|\{y\in S:d_E(y)=3\}|\ \ge 4.
$$

In particular one exterior vertex never suffices. Two suffice for
the inequality only if both have degree three in $E$. Here $d_E$
denotes degree in the induced graph on $E$.

For a single move, retain the old colours on the common part of
$E$. If the newcomer misses a colour there, use it. Only the newcomer
can cause clashes. This proves the opening assertion.

The theorem presupposes a colouring of $E$. If none exists we get a
witness entirely in $E$. In fact a hole **anywhere** in $U$ forces
this alternative. See [PairRow.test](SinkOutside.lean).

## Why one vertex cannot do it

1. **Extend.** Any colouring of $E$ extends to $H$. Each vertex of
   $U$ has degree at most four in $Y_t$. In each component the
   contact lost its edge to $Q$. Colour greedily towards this last
   vertex. In every resulting colouring the four pairs show the
   same set of colours, by the [three-seat argument](SinkRowPalette.lean).
   Recolouring one component cannot change its contact. Another
   pair fixes the palette and the partner fixes the other entry.
   This works for a two-colour palette as well.

2. **Read a contact from the exterior.** Let $z$ be a contact in
   component $C$, and $x$ its neighbour in $Q$. In a colouring $f$
   of $H$, give $x$ the colour $f(z)$ and keep the colours on $E$.
   This is proper on $E+x$. Now $C$ cannot be coloured against that
   boundary. A solution would change $z$ alone among the contacts.
   Each residual list has at least the internal degree, so all
   are tight. In particular every vertex of $C$ has degree four in
   $Y_t$, proving the assertion about holes.

   Use the [boundary equation](BoundaryOutside.lean) with integer
   weights $w$ on $C$ summing to zero on each nonsingleton block
   and $w(z)=1$. Such weights exist by [rooted](BoundaryPath.lean).
   Put $W(y)=\sum_{u\in C\cap N(y)}w(u)$. For each colour $j$,

   $$
   \mathbf 1_{f(z)=j}+\sum_{y\in E,\ f(y)=j} W(y)
        =\sum_{u\in C} w(u).
   $$

   The same coefficients work at every position. The first term is
   exactly the contribution of $x$, whose only neighbour in $C$ is
   $z$. See [certificate and equation](SinkReadout.lean).

3. **Count clashes.** If an extension shows a colour other than
   $a$ at a contact, it shows that colour in every pair. Each of
   those four components has a clash. Otherwise put its original
   colouring back, contradicting step 1. Thus there are at least
   four distinct clashing vertices in $U$.

4. **Change one exterior vertex.** Start with a colouring of $H$
   showing $a$ at all contacts. Change only $y$ on $E$ and extend
   again. If a contact changes, step 3 puts four neighbours of $y$
   in its new colour in the starting colouring. It has at most
   five neighbours in $H$. Thus a third colour is available at $y$
   even in the starting colouring of all of $H$. Use it, leaving
   every contact alone. Subtract the equations in step 2 for the
   old colour of $y$. We get $W(y)=0$ for every contact test.
   The proposed change therefore cannot affect any contact.

   More generally, if $y$ has nonzero weight in any balanced test
   on an attached component, it already sees the other three
   colours in $E$. This holds in particular if it has just one
   edge to that component. See [frozen](SinkFrozen.lean).

## Finish the count

If all contacts show $a$, any three seats can use the other three
colours. A witness omitting a seat is then impossible. Thus in the
case of the theorem some contact differs from $a$.

Minimize the number of clashing edges among colourings of $H$
with a contact different from $a$ and all clashes covered by the
original $S$. We may try any legal change at a single vertex
$y\in S$ of $E$ and extend again. We cannot arrive at all $a$,
by applying step 4 backwards.

Let $r=d_E(y)$ and let $m$ count clashes at $y$ in the minimum.
Every colour available there in $E$ occurs at least $m$ times on
its neighbours in $U$. Hence $m\le 5-r$ and, for $r\le 3$,

$$
(4-r)m\le 5-r.
$$

Only $r=3$ allows $m=2$. Sum and use step 3.
[RowFrame.charge](SinkTransport.lean) and
[PairRow.common](SinkKeepRow.lean) prove the result.

## A consequence for Kempe changes

Start again with all eight contacts of colour $a$. Choose a second
colour $b$. Switch any collection of the $a,b$ components of **$E$**
and extend arbitrarily. Each contact follows exactly one component.
Indeed, the loss of its $a$ indicator is additive over the switched
components by the equation. Each individual loss is zero or one,
and switching all components gives total loss one.

The four pairs follow the same unordered pair of components.
Switch just one component and read the palettes to see which pairs
follow it. Thus either one component moves all eight contacts or
two components each move one contact in each pair. Neither can
be a singleton by step 4. See [follows](SinkKempe.lean) and
[two_controls](SinkTwoControls.lean).

This leaves two genuine obstacles. The smaller exterior may itself
be uncolourable. When it is colourable we have no general way to
force a colouring below the clash bound. The argument also starts
in the two-blank equality case. It does not remove critical density
from the [full proof](SHUFFLE.md#where-density-still-enters).

[Keep just one pair](FOUR_TESTS.md) allows blanks in the exterior
and uses four simultaneous tests to constrain connecting paths.
