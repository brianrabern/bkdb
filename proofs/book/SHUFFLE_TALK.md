# Why does the vertex shuffle work?

A ten-minute introduction to the [v3 draft](https://github.com/brianrabern/bkdb/blob/ac2db67/proofs/book/manuscript/paper.pdf)

Suppose our graph has maximum degree nine and contains no nine-clique.
We want to colour it with eight colours. Can we split it into two
four-colourable graphs?

Divide the vertices into two parts, minimising the total number of
edges inside the parts. A vertex with at least five neighbours on its own side
could move across and save an edge. So both sides have maximum degree
at most four. By Brooks, all that stands between us and a four-colouring
of each side is a component that's a five-clique.

Why not simply forbid five-cliques before we minimise?

## What we get in exchange for a five

Now a vertex $x$ with five neighbours on its own side can get stuck.
It has just four neighbours across, and they form a clique $Q$.
Putting $x$ across would make a five. Fine. Put it across and bring
back one member $w$ of $Q$.

One side of this exchange is particularly nice. If we already have a
colouring over there, $x$ can take the colour of $w$. So we can work
on one side at a time.

On the side we're trying to colour, take a minimal obstruction $J$ to
four-colouring. Call a vertex of degree five in $J$ high and one of
degree four low. Exchange a high $x$ for $w$. We've destroyed $J$.
Of course we may have created another obstruction.

Here is where the analogy with shuffling cliques seems to break down.
If we took a vertex out of a five we could watch the four it left.
An arbitrary 5-critical graph needn't come back in one piece.
The next obstruction could pick up just a few of its vertices.

## How few can it pick up?

Let's grant ourselves a supply of exchanges and see what we need from
them. Work in a mutually reachable class of positions we can't leave.
Put $A=V(J)-x$ and follow a path back to the starting position. Stop at
the first exchange authorised by a witness $K$ meeting $A$. The rules
we impose keep $A$ and $w$ here and $x$ across until then.

Draw three things on the board. On the left put $S=V(K)\cap A$.
Put $w$ in the middle if it belongs to $K$. On the right put the
remaining vertices $B$ of $K$. Let's arrange that $A$ is four-colourable
and $w$ has at most three neighbours in $A$. Then $B$ is nonempty.
If $w$ is present it needs a fourth neighbour. If it's absent $K$
can't lie in $A$.

At least four edges leave $S$. The proof takes a line. Colour each shore
separately and try the four cyclic shifts on one shore. Each crossing
edge spoils just one shift.

Suppose $w$ is present. It could take three of those edges. That leaves us only one
edge from $S$ to $B$. **Count the cut from the other end too.**

$$
8 \le |\delta_K(S)|+|\delta_K(B)| = 2e_K(S,B)+d_K(w)
\le 2e_K(S,B)+5.
$$

So we need at least two edges directly from $S$ to $B$. If $w$ is
absent we need four.

## Who can supply the two edges?

A high already used all five places. But if it lost $x$, hasn't it
just got a place back?

Try the exchange backwards.
The trial lemma says that if the incoming vertex sees a vertex in a
witness, the outgoing vertex already saw it. Apply this to the reverse
trial, with $K$ as witness. Every vertex of $S$ that lost $x$ sees
$w$. That place is taken too, even if $K$ doesn't use the edge.

The work in §5 is to prove that these places really stay occupied.
It gives the following precise statement. In the union of $A$, $w$
and $V(K)$, a vertex $v$ of $S$ has at most its old degree in $J$,
plus one if it is a low that could be released. Release is measured
on the whole side. In particular a low in $J$ may have a fifth
neighbour on the side, outside $J$.

So **two different releasing lows of the old witness are needed**.
We can finish if we can arrange a departure with at most one.

## Where the pages go

Here are the two questions I would put to a class.

**Can we find one good departure directly?** Sections 9–10 do
something much more global. Outside the Ore case the density theorem
gives at most $h+2$ lows for $h$ highs. An active high can mark two
fixed low neighbours missed by its prospective replacements. If two
highs want the same mark, moving one can disqualify the other. We
arrange the marks simultaneously, account for the highs that couldn't
move, and show that at most one releasing low is left. This also makes
the witness induced, so deleting $x$ really does leave a four-colourable
graph. The question is whether we can see the shortage of exits
directly from the *choices* of replacement.

**How much freedom do we really need to exchange vertices?**
Sections 2–4 start with a partial partition. Charge five per vacant
vertex, and add a correction for certain trees of four-cliques.
That buys freedom to move a vacancy. We keep records so that after
many exchanges we can still recognise the available partners and
try the reverse exchange. A simpler way to preserve that freedom
would shorten the front of the proof.

The present proof treats the Ore exception separately. A small
example is made from two fives by deleting an edge of one and splitting
a vertex of the other between its ends. The resulting nine has two
nonadjacent highs. Neither has a high mate to keep in place.
Sections 6–8 reduce the persistent Ore case to these nines and then
allow exchanges at either tip. At a minimum each such exchange would
have to replace one nine by another. Counting the possible tips rules
this out, using an idea of Wang's.

For a first reading I'd start with Figure 1 and §5, then jump to the
last two proofs of §10. The question I'd come back to is whether a
single well-chosen exchange could do the work of the simultaneous
marking argument.
