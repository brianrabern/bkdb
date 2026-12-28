# Two separated components for three agreeing vertices

There are two distinct questions here. Can we force two separated
connected sets? Yes, even among the **original** lows. Must each of
them see all three vertices? That is still open. The distinction is
between a tree on three parts and two sets each reaching all three
terminals.

## The result

Work in a least counterexample to [Conjecture 12.1](HIGH_CLIQUES.md#2-the-conjecture).
Let $R$ be a proper induced subgraph. Suppose distinct $x,y,z$ have each
lost a neighbor and agree in every four-coloring of $R$. Let $x,y$ be
high in the original graph. The third vertex $z$ may be low.

Fix **any** four-coloring of $R$, and call the common color $a$.
Set the three terminals aside. Take the following three parts on the
exterior of the remaining lows in $R$.

* The high clique containing $x$, including $x$.
* The high clique containing $y$, including $y$.
* Everything else on the exterior, including $z$.

The first two cliques are restricted to $R$. A singleton counts.

> There is another color $b$ and there are two distinct connected
> components $D,U$ of the original lows with the terminals removed.
> Both components lie wholly in $R$, and neither has an edge to the
> deleted vertices. Each has contacts of color $a$ or $b$ in two
> different parts. We can choose a pair of parts for each component
> so that these two pairs form a tree on the three parts.

In particular the two components are disjoint and have no edge between
them. For either of the first two parts the only possible contacts are
the terminal itself and its unique neighbor of color $b$ in its high
clique, if there is one. The third part can contain many cliques.

[Lean statement](../proofs/bk9-core/AgreementBranches.lean) ·
[Choice of parts](../proofs/bk9-core/AgreementZones.lean) ·
[Two independent turns](../proofs/bk9-core/AgreementTerritory.lean) ·
[Extension over a component](../proofs/bk9-core/AgreementDistrict.lean)

## Why two?

Try interchanging $a,b$ in just one of the three parts. First assume
all three interchanges are proper on the exterior. None extends. Each
separates the three terminals, so each must be blocked on some component.

Here one can go beyond the [minority lemma](ONE_MORE_DELETION.md).
The [two-contact theorem](PAIR_CLOSURE.md) applies to the *successful*
initial coloring of a component. For a fixed interchange it gives two
exterior contacts such that turning both or turning neither guarantees
an extension, whatever the other contacts do. If every choice extends,
the component is irrelevant. This uses majority closure of blocked assignments. We use
[Binary.protect](../proofs/bk9-core/PairClosure.lean) directly, which
allows arbitrary contact multiplicities.

Take a component $D$ blocking the first interchange. Its two protecting
contacts must straddle the first part. Both must have color $a$ or $b$.
Otherwise one could change the turn decision at an unmoved
contact, putting the two decisions in step without changing a color.

**Turn the part containing neither contact.** This time $D$ has to
extend. A different component $U$ must block the turn. Its two contacts
straddle this third part. These are the two edges of the tree.

Why do the components survive intact in the original graph? In a
blocked component the lists have size at least the internal degrees.
If any vertex had lost a neighbor, its list would have a surplus, and
one could color toward that vertex. So all the original neighbors of
every vertex in the component are still present. In particular no
omitted low vertex joins the two components.

## Why the turns are proper

If $z$ is high, all exterior edges are internal to the three parts.
Every $b$ other than $a$ works. In fact the Lean theorem
`territories` allows any partition that separates the terminals and
does not cut a bichromatic exterior edge.

If $z$ is low, it has at most three neighbors left. By the
[mixed agreement lemma](../proofs/bk9-core/AgreementLowPort.lean),
$x$ belongs to a high four-clique on which $z$ already has a contact.
The same holds for $y$. By single contact, at most one neighbor of
$z$ lies in each of these cliques. Avoid the two colors on those
neighbors. This leaves at least one choice of $b$. No edge cut by
the partition then has colors $a,b$.

## The remaining gap

A low triangle with a common neighbor has three other contacts, the
[three mates](DIRECT_CONTACTS.md). Deleting the triangle gives exactly
the hypotheses above. Thus there must be two such components elsewhere.
When all three mates are high, these are entire low components of the
original graph. When one mate is low, it is set aside before taking
components.

By [single deletion](ONE_MORE_DELETION.md), at least one of the two
components misses a terminal directly. Even if all the chosen contacts
are terminals, the patterns $xy$ on one component and $yz$ on the
other would satisfy the tree conclusion. The second issue is that a
contact may be at a different high in the same clique. The proof does
not remove either possibility. And the original graph need not yet
have a known source of three agreeing terminals when every high has at
most two contacts in each low component.

Run `lake build LowSplit ForcedEdge` and then
`lake env bash verify-agreement.sh` in `proofs/bk9-core`.
