# Put any return last

[Why the shuffle works](SHUFFLE_TALK.md) · [The earlier erasure argument](EXTERIOR.md) · [Lean](UnseenExits.lean)

[Which witnesses can coexist?](WITNESS_UNION.md) strengthens the bound below when there are only two old exits. For three spares in a row of four, any two returns must supply eight distinct exterior sources between them.

Suppose three replacements can all use the same two edges out of
the old obstruction. How much work can those edges really do?

Draw the old obstruction. Draw the first return. When we draw
the second, the two edges may still be there, but both ends are
already on the page. They do nothing to connect the part we have
drawn to the part we have yet to draw.

The extra edges we need can only come from **disagreements between
the returns**. This gives a bound even if the exterior is arbitrarily
large. We do not have to find a connected set hitting all the exits.

## The inequality

Work on side $X$ in a sink of the selected moves in a minimum BK
counterexample. Let $W$ support a 5-critical witness and let $Q$ be
a nonempty set of distinct [offered spares](RIVAL_CUTS.md) for $W$.
Each comes from a ready row of at least three vertices including
two highs of the witness, with a permitted departure of one of them.
The rows and the departing highs may differ.

For each $i\in Q$, choose a 5-critical witness $J_i$ containing $i$
immediately after its swap. Write $T_i$ for its support. At a local
minimum of the number of minimal uncolourable supports, such choices
exist if $W$ is itself a minimal uncolourable support. Indeed, the
swap destroys $W$, so it must create a support through $i$.
See [immediate](ImmediateReturn.lean). The inequality works for
**every** choice of the returns, whenever they exist.

Let $e(W)$ count edges of $G[X]$ from releases in $W$ to $X\setminus W$.
Put a release $v$ of $X\setminus W$ in $D_j$ if, for some $k\in Q$,

* both $T_j$ and $T_k$ contain $v$, and
* a neighbour $z$ of $v$ in $X\setminus W$ belongs to $T_k$ but
  is missing from $T_j$.

Here release status is measured on $X$. The edge $vz$ is a genuine
exit of the return with $j$, and $v$ is low in $J_j$. Indeed, $z$
remains on the side after the swap, and a high uses all five of
its side neighbours. See [split_exits](UnseenExits.lean).

**Theorem.** Give return $j$ weight $p_j=2$, raised to $3$ if
$J_j$ has no four-edge cut with at least two vertices on each side.
For **every** $i\in Q$,

$$
  \sum_{j\in Q}p_j \ \le\ e(W)+
    \left|\bigcup_{j\in Q\setminus\{i\}}D_j\right|.
$$

For example, with three spares and two old exits, **any two** of
the three returns must supply at least four distinct exterior
releasing lows between them. Each must disagree with some other
return, possibly the third one. Vertices private to just one return
contribute nothing. Nor does a shared vertex at which the returns
agree on all exterior neighbours.

## Proof

Draw $W$ first. Add the returns in any order, keeping $i$ for last.
At step $k$ let $M$ be the union of supports already drawn, including
$W$. In $J_k-k$ cut off $B=T_k\setminus(M\cup\{k\})$.

Both shores are nonempty. Of the five side neighbours of $k$ after
the exchange, at least two are in $W$ and at least two are fixed
contacts outside $W$. The witness needs four neighbours. It therefore
meets $W$ and contains a fixed contact outside it. The [private
component lemma](PrivateSides.lean) excludes that contact from
every witness while $k$ is across. This includes all the earlier
returns, even if they use other rows.

Let $a$ be the number of crossing edges in $J_k-k$. The two cuts
in $J_k$ at the respective shores give $2a+d_{J_k}(k)\ge8$.
Hence $a\ge2$. If either shore is a singleton, minimum degree
four gives $a\ge3$. Otherwise, in the absence of a proper four-cut,
the right side rises to ten and again $a\ge3$.
See [crossing_bound](UnseenCut.lean).

Orient the crossing edges into $B$. For an edge $vz$ choose an
earlier witness containing $v$, using the original one if possible.
Since $z\in X\setminus W$, it was present at that earlier position.
The [fixed-vertex lemma](FixedTrace.lean) would have put $z$ in the
earlier witness if $v$ were fixed. So $v$ releases. It has five
side neighbours and needed at least four in the earlier witness.
Thus $z$ was its only missing neighbour there.

In particular **all neighbours of $v$ in $X$ are now drawn**.
Any neighbour not already drawn was outside $W$, hence present at
the earlier position, and could only be $z$. This proves both that
the tails at this step are distinct and that none can be used at
a later step.

If $v\in W$, charge the old exit $vz$. Otherwise the earlier
witness was some $J_j$ with $j\ne i$, and $v\in D_j$ by comparison
with $J_k$. Summing proves the inequality. See
[last_free](UnseenFamily.lean) and [split_bound](UnseenExits.lean).

## Start with every old witness

The proof only needed an earlier witness for each drawn vertex,
and every undrawn vertex of $X$ to have stayed on the side. Thus
we may start with the union $H$ of all current witnesses. Put
$U=X\setminus H$. At a local minimum let $Q$ now be **all distinct
spares offered on any minimal uncolourable support**. We get

$$
  2|Q|\ \le\
  |\{v\in X: v\text{ releases and has a neighbour in }U\}|.
$$

No release on the right can be high in any current witness.
The [formal statement](UnseenOffers.lean) counts a spare just once
even if several witnesses offer it.

We can also charge each component $C$ of $G[U]$ separately. For
every spare with a private contact used by a return in $C$, cut off
just the new vertices in $C$. The rest still meets $H$, and a tail
outside $C$ must be in $H$ since no edge joins different components
of $G[U]$. A release in $H$ can have at most one neighbour in $U$.
So **different components draw on disjoint sets of releases**.
A spare with contacts used in several components must pay in each.
See [component_budget](UnseenFamily.lean).

## What is left

The [previous bound](EXTERIOR.md) inside every attached exterior
still uses its connected erasure. The inequalities here work
without one. They locate exactly where to look for additional
sources when the same old exits are reused. We have no upper bound
on how many of those disagreements the shuffle allows, and the
local minimum alone does not guarantee an offer. The proof of BK
still uses density.
