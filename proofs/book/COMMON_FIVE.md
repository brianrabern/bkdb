# One witness for all the spares

[Replay](REPLAY.md) · [Theorem in Lean](CommonFive.lean) · [Where density enters](SHUFFLE.md#where-density-still-enters)

If two returns cross, how many new exits can the second one find?
Only the old vertices missing from the first return can help for free.
This lets us compare the two returns even when neither contains the other.

Work on one side of a sink of the selected shuffle under the minimum
counterexample hypothesis. Take an [offer](PrivateSides.lean) with
at least two spares. Call a cut **proper** if both shores have at
least two vertices. Count actual side edges from releases in the
witness to vertices outside its support as exits.

**Theorem** ([Offer.cut_six_or_common](CommonFive.lean)).
At least one of the following occurs in the sink.

1. A witness has a proper four-edge cut.
2. A witness has at least six exits.
3. There is a single witness $H$ on $U$, disjoint from the entire
   spare pool, that can be reached after **every** choice of spare.
   The intervening moves avoid the old remainder. At each of these
   positions $U$ has exactly five exits. At one such position these
   are precisely the edges of a proper five-edge cut of a witness
   in the sink, allowing the replacement of one outside endpoint.

**Corollary** ([Offer.cut_of_exit_bound](CommonFive.lean)). For
$n=4$ or $5$, if all witnesses in the sink have at most $n$ exits,
some witness has a proper cut of size at most $n$. In particular a
uniform bound of four forces a proper four-edge cut. There is no
restriction on the orders of the witnesses.

## The third edge

Write $J,W,x$ for the starting graph, its support and the departing
vertex. Use the two walks of [the replay argument](REPLAY.md).
First replace $x$ by $w$ and walk to a returning witness $F$ on $T$.
Replay with $q$ and continue to a witness $I$ on $Y$. Write
$$
A=W-x,\quad S=A\cap T,\quad R=A\cap Y,\quad
B=T\setminus(A\cup\{w\}).
$$
Both $S$ and $R$ are nonempty. Let $M$ be the other members of the
starting row. Put $d(S)=e_J(S,A\setminus S)$, $m(S)=|M\setminus S|$,
and let $n(D)$ count exits of $W$ starting in $D\subseteq W$.
Write $a,b$ for the exit counts of $T,Y$ at the respective returns.

Suppose there is no proper four-edge cut in any of the three graphs.
**Deleting any vertex leaves every nonempty proper shore with at
least three edges out.** For a singleton this is minimum degree.
Otherwise restore the vertex on either side. The two cuts cost at
least ten together, and the restored vertex contributes at most
five. See [three_at_deleted](ProperFour.lean).

First assume $w\in T$, $q\in Y$ and $G[B]$ is 4-colourable.
The following inequality has **no exit bound**.
$$
d(S)+m(S)+3\ \le\ a+n(R\setminus S).
$$

Indeed, $d(S)$ edges back into $A$ and $m(S)$ edges from $w$ to
missing mates are exits of $T$. If four more exits start in $B$ we
are done. Otherwise [the exterior stays put](ReplayFront.lean).
The two private contacts of $q$ leave it at most three neighbours
in $A\cup B$. Thus $Y$ extends beyond $A\cup B\cup\{q\}$.
After deleting $q$, at least three edges of $I$ run from the known
region $Y\cap(A\cup B)$ to this fresh region.

* Those from $B$ cost exits starting in $B$ by fixed-neighbour
  retention and the five-place bound at a release.
* Those from $R\cap S$ are old exits. Their sources kept their
  neighbourhoods apart from the exchange at $x$. Their targets are
  outside $T$, so they cost further exits of $T$, distinct from the
  edges back and those from $w$.
* Only those from $R\setminus S$ can escape this charge. They are
  among the $n(R\setminus S)$ old exits.

This proves [Offer.replay_charge](ReplayCharge.lean). Applying the
same deletion bound to $F-w$ gives a second inequality. At least
three old exits already start in $S$ and go to $B$, so
$$
3+n(R\setminus S)\le n(W).
$$
See [Offer.three_spent](ThreeBeyond.lean).

## Crossing costs too much

Suppose $n(W),a,b\le5$. Then $n(R\setminus S)\le2$, and the first
inequality gives
$$
d(S)+m(S)\le 2+\min(2,|R\setminus S|).
$$
Here each old vertex supplies at most one exit. The same bound holds
for arbitrary $n(W)$ if $a\le4$, since $d(S)+m(S)\le a$.

We can restore $T$ after the longer walk. Indeed $d(S)\ge3$
since $S$ misses an old neighbour of $x$, so at most two exits of
$T$ start in $B$. Restore $w$ by replay. Assuming the second exterior
is also 4-colourable, the same argument now gives the bound with
$R,S$ interchanged. It does not require an exit bound on the restored
copy. See [Ready.five_replay](FiveReplay.lean).

Containment is impossible since an empty difference would give a
cut of size at most two after deleting $x$. Put $L=S\setminus R$
and $Z=R\setminus S$. The row estimate in [NestedCuts](NestedCuts.lean)
bounds the neighbours of $x$ in the two differences by
$1+m(S)+m(R)$. Uncrossing gives
$$
|\delta_J(L)|+|\delta_J(Z)|
\le d(S)+d(R)+1+m(S)+m(R)
\le 5+\min(2,|L|)+\min(2,|Z|).
$$
Each difference $D$ has cut size at least $3+\min(2,|D|)$.
A singleton costs four and a larger difference costs five.
The two lower bounds beat the upper bound by one.

## When a replacement can be omitted

We are left with a return omitting its spare or an uncolourable
exterior. In either case some witness $H$ on $U$ inside a return
omits that return's spare. Say $U\subseteq T$ and $w\notin U$.
Assume no witness in the sink has six exits or a proper four-cut.

* If $U$ meets $A$, put $D=U\cap A$. The cut of $D$ in $J$ gives
  exits of $U$, replacing $x$ by $w$ on edges to $x$ by the reverse
  trial. This cut is proper. In fact $|D|\ge4$, since either $D=U$
  or its cut in $H$ needs four distinct old exit sources. Also
  $D$ misses an old neighbour of $x$, since otherwise $w$ would see
  all five. Thus all five exits are accounted for.
* If $U$ misses $A$, take its cut in $F$. The complement contains
  an old vertex and $w$ if present. If $w$ is absent the previous
  size argument gives at least four old vertices in $T$. The cut is
  proper, and fixed-neighbour retention makes every cut edge an exit
  of $U$. Again these are all five.

[FiveBoundary](FiveBoundary.lean) proves equality of the edge sets.
Now replay the walk to $T$ with any other spare. Only $w$ changes,
so the same $H$ survives on the same $U$. All other spares were
across, so $U$ misses the whole pool. Fixed vertices are invariant
in the sink. Each remaining vertex of $U$ has five side neighbours
and the same neighbours in $U$, so the exit count is unchanged.

## What remains

This is a constraint on a sink with an offer. It does not supply
the offer or rule out large exit counts. In particular the earlier
[four-cut reduction](CUTS.md) allows a four-clique of lows behind
four edges. A witness with five exits that is independent of the
spare may also lie wholly outside $A$. The main proof still uses
critical density.
