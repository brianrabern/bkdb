# What can replace the artificial edge?

[First return](SHUFFLE.md) · [Three equal colours](THREE_ENDS.md) · [Lean audit](CompareAudit.lean)

In the immediate case we have a witness on $T=S\cup\{w\}\cup B$.
The four fixed vertices in $B$ form a clique. Its four edges out
in the witness go to $w,w,u,v$. The old colouring of $S$ extends
to $w$, since $w$ is high, uses every side edge and sees just three
vertices of $S$. But $w,u,v$ always get the same colour there.
Adding $wu$ and taking a critical subgraph gives a smaller graph $F$
on $U\subseteq S+w$.

Can a shuffle supply the missing edge? Suppose both ends release.
Allow any number of moves in the sink, then replace **both** $w$
and $u$ by arbitrary vertices on the resulting side. Leave the
rest of $U$ in place. If all edges of $F$ survive this substitution,
there is an actual witness inside $S+w$ at the original position.
This contradicts the colouring. Even identifying nonadjacent vertices
is allowed in this argument.

The useful fact behind this negative answer concerns all witnesses.

## Fixed vertices determine the support

Work on one side in a sink of the selected move relation. The fixed
vertices are the same throughout. Write $D$ for this set and $R_s$
for the releases here at position $s$. A witness is a 5-critical
subgraph of the side. We distinguish its support from its edge set.

**Projection theorem.** Let $T$ support a witness at $s$ and $Y$
support one at $t$. If $Y\cap D\subseteq T$, then at $s$ there is a
witness on some $X\subseteq T$ with
$$
X\cap D\subseteq Y\cap D,\qquad |X|\le |Y|.
$$

**Corollary.** Across the entire sink the fixed parts of
inclusion-minimal witness supports form an antichain. Two such
supports with the same fixed part have the same order.

Indeed minimality gives $X=T$. Apply the theorem in both directions
for the last assertion. Minimality here means that every proper
subset induces a 4-colourable graph in the host.

### Proof of the theorem

1. **Match the changes.** Give each vertex the two lists of recorded
   carriers containing it, one for each side. Every recorded carrier
   has four occupants on its recorded side throughout. Hence a swap
   preserves both lists at the exchanged place. Match the newcomers
   at $t$ bijectively to the absentees from $s$ by these lists and
   fix all common vertices. Call the resulting map $p$.

   Each matched pair is a legal trial at $s$. In fact each vertex
   changed sides, so at a departure it belonged to a domain, which
   persists back to $s$ around the sink. If one is a player, the
   common lists give the other the same name. Otherwise the same
   two opposing records serve both large vertices. A player cannot
   belong to two opposing records. See [RowMatch](RowMatch.lean).

2. **Project edges.** For a newcomer adjacent to a common vertex
   in an old witness, the trial test gives the edge to its match.
   The same holds for any common release by coincidence of opposite
   fours. Two adjacent newcomers release at $t$ and read the same
   opposite carrier, so their distinct matches see each other at $s$.
   Thus all edges of the witness on $Y$ project. A colouring of $p(Y)$
   would colour $Y$. Take a critical subgraph on $X\subseteq p(Y)$.
   Only fixed vertices of $Y$ can appear as fixed vertices of $X$.
   See [SinkProjection](SinkProjection.lean).

3. **Recover the support.** Every release of $X$ has a fixed
   neighbour in $X$. Otherwise four of its neighbours release and
   together with it form a forbidden five. That fixed neighbour is
   in $T$. A fixed witness vertex can miss a side neighbour only
   in a counted tree attached by that one edge. A release in such
   a tree would force a second contact. Thus the release is in $T$
   as well. This proves [fixed_descent](FixedSupport.lean).

Step 2 alone permits different old witnesses for different fixed
vertices. In particular a witness smaller than **every** witness
at $s$ has to use a fixed vertex that occurred in **none** of them.
See [ArtificialEdge](ArtificialEdge.lean).

## The four and the two ends

A witness meeting the fixed four contains it all. Indeed a missed
edge at a fixed vertex cannot belong to a triangle of the side,
by the same one-edge attachment rule. Consequently at every $t$,
the graph induced by
$$
R_t\cup (D\cap T)
$$
becomes 4-colourable on deleting **any one** vertex of $B$. Otherwise
project a witness. It must miss the whole four and hence fit in
$S+w$. This is [four_free](FixedSupport.lean).

To apply this to arbitrary substitutes, we need one more observation.
If a vertex here sees three neighbours in $T$ of a release in $T$,
then it belongs to $T$. If one of the three is fixed, an outsider
would lie in a one-edge attachment there. Its edge to a second
neighbour would put that attachment back in the witness. If all
three release, they form an eight-clique with the original release
and the common opposite four. An outsider sees at most one vertex
of that eight.

Now each end of $wu$ has at least three other neighbours in $F$.
All three edges are real and their other ends stay put. Thus a
fixed substitute already lies in $T$, since it was here originally.
All other substitutes are releases at $t$. The image uses at most
two vertices of $B$. The preceding colouring result rules it out.
The [Lean proof](EndpointLift.lean) extracts the smaller witness
before invoking the colouring.

## When the whole four disappears

Suppose $w$ belongs to an exchange domain with at least two members
here. If $w$ is across at $t$, even $R_t\cup(D\cap T)$ itself is
4-colourable. To see this, enlarge the domain whenever a member
leaves, by including its replacement. The two record lists show
that this is still a domain and the number here never decreases.
See [FollowRow](FollowRow.lean).

If a witness touched $B$, it would contain a vertex of $B$ adjacent
to $w$. Trials with $w$ would give this fixed vertex two releasing
neighbours in addition to its three clique mates. All five contacts
would be compulsory, impossible. When the four does return, $w$
must return high. Its two edges into the four leave just two other
edges out, so the two-cut lemma applies again. See
[FixedFour](FixedFour.lean) and [FourReturn](FourReturn.lean).

The open issue is how to control witnesses using fixed vertices
outside $T$. The projection gives no trial inequality at an old
fixed vertex absent from all old witnesses. The argument excludes
a proposed way to realise $F$, and leaves the immediate four itself
open. The full proof of BK still uses critical density.
