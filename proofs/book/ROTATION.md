# The moving nine

**Theorem.** At a minimum of the [number of Ore supports](NineMinimum.lean)
on the side being coloured, there are none.
This is [`no_ore_minimum`](BookProof.lean). It finishes the
[three-edge proof of Borodin–Kostochka](BookProof.lean).

Here is the last argument. We use the idea of counting representatives
in [Wang, §6](https://arxiv.org/pdf/2612.33470v1#page=25).
The proof below allows arbitrary pairs on the four-clique, including
pairs that overlap in one vertex.

## One extra representative

Suppose some Ore support remains. By [the replacement lemma](STATIONARY.md)
it is a quiet nine. Write $X$ for the side being searched. The nine
consists of a triangle $T$, a four-clique $D$ anticomplete to $T$,
and two nonadjacent tips seeing all of $T$ and complementary pairs
in $D$. Either tip has two possible replacements. Each trial stays
at a minimum and the entrant becomes a tip of another quiet nine.

Follow all such trials starting here. Call a vertex a **representative**
if it occurs as a tip anywhere along these walks. It has a fixed
label, the five-clique formed by the tip and its four neighbours
on the opposite side at an occurrence. The [separation and label
lemmas](Labels.lean) say that distinct representatives are adjacent
exactly when their labels agree. In every state at least four members
of each such label are across from $X$.

Each representative has a unique **type** $(T,D)$.

* At an occurrence of $x$, its five neighbours in $X$ cannot move.
  A moving neighbour would have the same label, but $x$ is the only
  member of its label in $X$. This also holds at the other tip.
  Thus all seven vertices of $T\cup D$ stay in $X$.
* The triangle is determined by $x$. Its only four-clique in $X$
  is $T+x$. In another occurrence the old triangle is still there.
* Any competing four-clique $D'$ from a second occurrence contains
  two neighbours of $x$ in the first nine. An outside vertex of
  $D'$ would see both, contradicting the single-edge attachments of
  a quiet nine. The four avoids $T$ and the two moving tips, so it
  equals $D$.

See [NineSpin](NineSpin.lean), [NineTags](NineTags.lean) and
[NineBody](NineBody.lean). Representatives of the same type are
independent. An edge between two would extend the four formed by
one tip and its triangle, contrary to [exposure](OpenNine.lean).

Count a type as present when one of its representatives lies in
$X$, even if the nine itself is absent. **Every type is present at
the start.** Indeed, when a tip enters, the other tip of the new
nine is already there. Trace the type back one step at a time.

If there are $n$ types, at least $n+1$ representatives start in $X$,
since the initial nine has two of the same type. They have distinct
labels. Each such label contains at least three representatives,
the tip and two replacements at a witnessing occurrence. Hence
there are at least $3(n+1)$ representatives. Some type has four.
This is [`four_reps`](NineCount.lean).

## Eleven vertices

Choose four representatives of that type, including both tips of
one occurrence. We get an independent set $R$ of four vertices,
each seeing the triangle and exactly two vertices of the four-clique.
Their pairs cover the four-clique. This is the entire configuration
needed by [`forced_fan`](NineFan.lean).

Colour the rest of the graph with eight colours by minimality. Write
$L(v)$ for the available colours. Each list has size at least the
internal degree minus one. Thus

| Vertex | List size at least |
|---|---:|
| $t\in T$ | 5 |
| $x\in R$ | 4 |
| $v\in D$ | $2+r(v)$, where $r(v)=|N(v)\cap R|$ |

The four positive numbers $r(v)$ sum to eight. In particular two are
at least two. We can prescribe **any** available colour at **any**
one vertex of $D$ and complete $D$ greedily. Save another vertex
with at least four choices for last.

### Colour the triangle against forbidden pairs

After colouring $D$, each $x\in R$ has at least two colours left.
Call the set of remaining colours $M_x$. To finish, choose distinct
colours for the three vertices of $T$ without containing any $M_x$.
Only pairs and triples matter.

If the first list has a colour outside all forbidden pairs, take it.
After deleting this colour from the other two lists, there are at
least $4\cdot3=12$ ordered choices. A forbidden pair or triple
rules out at most two, so at least four choices remain.

Suppose there are at most three distinct forbidden pairs and they
cover the first list. There must be three. Together with at most one
triple they have at most nine incidences. Some colour on the first
list occurs only once, in a pair. Take that colour and delete it
and its mate from the other lists. There are at least $3\cdot2=6$
ordered choices and the other two pairs forbid at most four.
See [NineAvoid](NineAvoid.lean).

### Why the four-clique cannot defeat us

If every colouring of $D$ fails, **every colouring leaves four
distinct pairs**. In particular each representative starts with
exactly four colours and loses both colours on its neighbours.
Prescribe at $v\in D$. Every colour in $L(v)$ must belong to the
list of each representative seeing $v$. Therefore $r(v)\le2$.
Since the sum is eight, all four values equal two. Lists now agree
across every edge from $D$ to $R$.

Pick two representatives seeing the same vertex of $D$. They have
equal lists and different neighbour pairs, since otherwise their
remaining pairs coincide. These two neighbour pairs cover three
vertices of $D$. Every other pair meets one of the two. Consequently
**all four representatives have the same four-list**. A colour on
the first triangle vertex outside this list avoids every forbidden
pair. This is the first easy case above, a contradiction.
See [NinePalette](NinePalette.lean) and [Fan.impossible](BookProof.lean).

## Finish

From the zero minimum, go to an ordinary sink. No Ore support can
appear there. The simultaneous board eliminates the other witnesses
at one position. Repeat on the other side, pulling the first
colouring back by a homomorphism after each step. The two disjoint
palettes give eight colours. [NineEndgame](NineEndgame.lean) proves
this reduction, and [BookProof](BookProof.lean) discharges its last
hypothesis. The [hitting lemma](../bk9-core/Hitting.lean) gives all
higher degrees.
