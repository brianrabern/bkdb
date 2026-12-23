# Four places on either side

[Lean statement and reduction](Crossed.lean) · [Moves after selection](RowMoves.lean)

A swap preserving a recorded carrier preserves its four occupants in
number. Thus **the two vertices exchanged belong to exactly the same
recorded carriers**, with sides included. This observation supplies
the index for a vertex with several records.

We prove the remaining local supply inequality. Let $x,y$ be releases
on side $X$ joined by a bare edge (no five-clique contains the edge).
Suppose $x$ belongs to a recorded extendible four $R$ on $X$. Write
$Q=N(x)\cap Y$ for its four neighbours on the other side. Write
$C(S)$ for a four together with all its completions. Every completion
$w$ of $R$ lies in $Q$, since $X$ contains no five-clique.

## Every completion works

**Insertion.** Suppose $w$ completes a new four $S$ after deleting
$x$. Mutual permission and the degree bound force $|S\cap R|=2$.
Delete one common vertex $u$. The two remaining triangles share the
other common vertex. A counted component meeting either triangle
would contain both, yet all its triangles at one vertex lie in a
single four. Their union has five vertices. Hence the five contacts
of $u$ lie outside the counted components and $u$ is a release.
Both common vertices therefore complete $Q$, since each sees $w$.
Together with $x$ and $Q$ they form a seven-clique. For a vertex in
a seven-clique the large-vertex insertion lemma already rules out
the obstruction. See [CrossFree](CrossFree.lean).

**Simultaneous replacement.** The bare edge uses one of the five
neighbours of $x$ in $X$. Two distinct extendible fours through $x$
must therefore meet in three vertices. If $x$ is in a seven-clique,
the two fives $R+w$ and $Q+x$ extend to sevens whose union is exactly
$R\cup Q$. Every five through $x$ lies in these eight places, so
there is only one own four through $x$.

Otherwise take a second four $S$ and a completion $z$ of it. Suppose
$w$ misses a vertex of $S$. In the five on $R\cap S$ together with
$w,z$, the vertex $w$ is then forbidden. Uniqueness of the forbidden
vertex forces $z$ to complete $R$ too. Now $R+w+z$ is a six sharing
a triangle with $Q+x$. The vertex of $S$ outside $R$ sees at least
four members of that six, contrary to the exterior degree bound for
this configuration. See [CrossFaces](CrossFaces.lean).

All the affected fours on $X$ can now use the same $w$. On $Y$ only
$Q$ is affected, by rigidity. Mutual permission and adjacency to
the entire carrier preserve each carrier exactly. Maximality of the
upper set then keeps the new partition in the family. Counting the
four occupants before and after gives the observation at the start.
See [CrossSwap](CrossSwap.lean).

## Count the partners

Start with a full primary minimum maximizing the number of represented
clique sixes, counting sides. Retain them while maximizing the upper
set. No new clique six can appear. In every state we consequently
omit exactly the fives fitting in eight places with an opposite
represented clique six. See [CrossSeed](CrossSeed.lean).

* **Both records present.** Use the entire pair of lists of records
  as the index of a nonplayer. The class of $x$ in $X$ lies among
  the completions of $Q$. Every completion of $R$ in $Y$ has this
  index. Outside the large case, a second completion of $Q$ gives a
  five and a six. If it lies in $R$, the five would have been omitted.
  Otherwise $x,w$ are twins, so $y$ sees $w$ and completes $Q$,
  contradicting bareness. In the large case there are at least three
  completions of $R$ and at most four of $Q$. If all four members
  of $R$ complete $Q$, all four members of $Q$ complete $R$.
  See [CrossCount](CrossCount.lean).
* **The opposite five is omitted.** The backing six $K$ supplies
  an own four through $x$ and two completions in $Q$. These two
  and $x$ form the triangle $(Q+x)\cap K$. The exterior degree bound
  again excludes any different own four through $x$. All three
  vertices have just the one record, $K$, and are players.
  For fixed $K$, two such triangles are equal or disjoint. Indeed,
  a vertex outside the displayed union seeing one central vertex
  sees no other vertex of the union. An outside member of a second
  five sharing that centre would see three. The two wings are
  anticomplete, so the triples coincide. Choosing any one triple
  and its complement in $K$ thus gives a consistent one-bit division.
  Exactly one member is here and two are available across the cut.
  See [CrossIndex](CrossIndex.lean) and [CrossTriple](CrossTriple.lean).

The free supply and this count give [selection](Crossed.lean) with
no further hypothesis on exchanges. After the holds, a row of $p$
clear witness highs with a common label has at least $p-1$ common
legal partners, or at least $p$ for a five. Each partner works for
each single high in the row. [RowMoves](RowMoves.lean) proves this
for the selected family. [The tree left behind](PERSISTENCE.md) gives
persistent trials for clear groups and constructs the return walks
for non-detachable departures.
