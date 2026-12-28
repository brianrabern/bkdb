# What can meet two paths?

Call a path from $x$ to $y$ a low path if all its internal vertices are
low in the original graph. The paths below have at least one internal
vertex. Separation of two paths means their interiors are disjoint and
no edge joins their interiors.

> **Two paths suffice to hit all the others.** In a least counterexample
> to [Conjecture 12.1](HIGH_CLIQUES.md#2-the-conjecture), let $R$ be a
> proper induced subgraph. Let $x,y$ be high vertices with at most four
> neighbors left. Suppose that $x,y,z$ are distinct and agree in every
> four-coloring of $R$. If there are two separated induced low paths
> from $x$ to $y$ in $R$ avoiding $z$, then every low path from $x$ to
> $y$ in $R$ meets their union internally.

The other path may have chords, may go through $z$, and may have edges
into the given paths. In fact a connected set of lows outside the paths
that sees $x$ can have **no edge to their interiors**. The same holds
for $y$. [Lean proof](../proofs/bk9-core/AgreementExhaust.lean)

Write $T$ for the union of the interiors and $W=R-T-x-y$.
The [two-piece argument](ONE_MORE_DELETION.md) gives two facts.

1. In **every** four-coloring of $W$ the neighbors of $x$ in $W$ use
   exactly two colors. The neighbors of $y$ in $W$ use the same two.
   This only uses the agreement of $x,y$ in $R$.
2. In the setting of the theorem every such coloring extends to $R$.
   Indeed, every single deletion at $x$ allows a separation of $x,y$
   by the Ore argument. Now apply the extension result with $z$.

## Isolation without criticality

Here is the useful part of the proof that uses only the first fact.

> If a connected set $C$ in $W$, of vertices of degree at most four
> in $R$, has an edge to $T$, then $C$ sees both $x,y$ or neither.

Suppose it sees $x$ alone. Take a vertex $v$ of $C$ with a neighbor
in $T$. If $v$ sees $x$, it has at most two neighbors in $W$. Change
its color there. This is impossible, since the colors on the two
neighbors of $x$ have to be distinct and their set is prescribed by
the neighbors of $y$.

Otherwise take a shortest path from $x$ to $v$ through $C$. Let $P$
be its interior. In a coloring of $W$, temporarily erase $P$ and $v$.
Only one neighbor of $x$ is still colored, so we can put $x$ back in
one of the two colors used on the neighbors of $y$. These neighbors
are still colored. The vertex $v$ has at least two options, since
it has lost neighbors in both $P$ and $T$ and misses $x$.

The two choices at $v$ cannot both fail on $P$. Membership of its
first color would change at exactly one contact in two blocked list
assignments. Hence we can restore $P$ as well. On forgetting $x$ we
obtain a coloring of $W$ in which a color used on the neighbors of
$y$ is absent from the neighbors of $x$. This contradicts the first
fact. Interchanging $x,y$ finishes the proof.

[Prescribing a color](../proofs/bk9-core/AgreementThird.lean) ·
[Arbitrary connections](../proofs/bk9-core/AgreementReach.lean) ·
[Isolation](../proofs/bk9-core/AgreementIsolation.lean)

## Returning to a least counterexample

There is no common neighbor $w$ of $x,y$ in $W$. Indeed $w$ is low by
clustering. By the [common neighbor lemma](../proofs/bk9-core/AgreementGate.lean)
it must see both path interiors. This accounts for all four neighbors,
so $w$ is isolated in $W$. Also $w$ differs from $z$, since $x,z$
agree. Give $w$ the color of $z$ in $W$. An extension to $R$ would
give that color to $x$, impossible.
[Lean](../proofs/bk9-core/AgreementOutside.lean)

Now suppose a connected set of original lows in $W$ sees $x$ and
has an edge to $T$. Travel in that set from a neighbor of $x$ up to
the first vertex $v$ seeing $T$. By isolation applied to the singleton
and the absence of a common neighbor, $v$ sees neither $x$ nor $y$.
Apply isolation to the whole segment through $v$. Some earlier vertex
sees $y$. The segment *before* $v$ therefore supplies a third low
connection separated from the given two. This contradicts the
[three-piece bound](../proofs/bk9-core/AgreementDescent.lean).
So the connected set has no edge to $T$. If it sees $y$ as well,
it once more gives a third separated connection.
[Adding the third piece](../proofs/bk9-core/AgreementAppend.lean) ·
[Final argument](../proofs/bk9-core/AgreementExhaust.lean)

This rules out a third internally disjoint path whenever two of the
three are separated and avoid the third agreeing vertex. It does
not assert that an agreeing pair must have even one low path.

Run `lake build LowSplit ForcedEdge` and `lake env bash verify-agreement.sh`
in `proofs/bk9-core`.
