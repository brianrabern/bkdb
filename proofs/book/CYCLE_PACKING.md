# What a low cycle pays for

[Preserving colours](OpenFives.lean) · [One moving group](PartialRows.lean) · [The two groups](CycleRequests.lean) · [The count](CycleCount.lean) · [Excess](CyclePacking.lean)

Use the [critical core](CUTS.md) before imposing the stronger cut
condition. As usual $H$ denotes the highs and $L$ the lows.

Choose **any** $C\subseteq L$ inducing a disjoint union of cycles.
Put $R=V(G)\setminus C$. Each vertex of a cycle has two neighbours in
$R$. Write these two names in a row. Suppose that, on each cycle,
no two names together meet all its rows. Repeated names are allowed.

**Theorem.** If there are $t$ selected cycles, then
$$
2|C|-4t+2\le |H|.
$$

In particular, we can take any such induced union of cycles of
length at least eleven without checking the names. Two vertices of
degree at most five can meet at most ten rows. More generally, if
each outside vertex meets at most $b$ vertices of a given cycle,
length greater than $2b$ suffices.

The point of selecting $C$ is that there is **no restriction** on the
other lows. They can even be adjacent to vertices of $C$.

## Where the two requests come from

Delete one vertex of a selected cycle $D$ and four-colour the rest
by criticality. The colouring outside $D$ fails to extend over $D$.
Consequently every row has the same two distinct colours, by the
[common list lemma](../bk9-core/Proof/CriticalLists.lean).
Group the names by these two colours. This gives disjoint groups
$A,B$ covering all the contacts, each meeting every row exactly
once. Each group has at least three names by hypothesis.

We want one arrow from each group. We also need one arrow for each
old edge of $R$. If there are at most $2|R|$ requests in total,
[reverse Hall](REVERSE_HALL.md) gives a nonempty $Y\subseteq R$
and a distinct outgoing place in $Y$ for each request meeting $Y$.
Four-colour the original graph minus one vertex of $Y$. Keep the
colours on $R\setminus Y$, as well as on cycles with no contact in
$Y$. The colouring used to define the groups has served its purpose.
The present colouring need have no relation to it.

**Both groups meet $Y$.** Use the [path or fork](FORK_ROWS.md) on
the two assigned tails. Whenever the tails occur together in a row
there is a row missing both, exactly the hypothesis needed for a
fork.

**Only $A$ meets $Y$.** We get only one tail $x\in A$, but all
colours in $B$ are now fixed. Take a row $xz$ with $z\in B$.

* If there is a $y\in B$ with colour different from $z$, aim
  $x$ at $y$. In a failed extension the two colours of $y,z$
  would exhaust the palette of the rows. So $x$ would have
  the colour of $y$.
* If $B$ is monochromatic, a failed extension would make $A$
  monochromatic too. Aim $x$ at any other member of $A$.

This proves the one-arrow assertion for either choice of the
moving group. The first kind of arrow points outside $Y$. The
second has at least two possible heads. Thus neither can force a
five inside $Y$. Choose all single arrows first, redirecting to
remove any five as in the [tree proof](REVERSE_HALL.md).

For the paired arrows we need the path and fork argument to preserve
the prescribed colours. Start the closed region in that proof with
$R\setminus Y$, where there are no outgoing arrows. Each repair adds
a disjoint closed region and retains the previous colouring.
[Lean](OpenFives.lean) proves this as `cover_keep`. As before,
colour the remaining vertices by Brooks and greedy extension.

This colours every old edge and makes every affected cycle extend,
contradicting criticality. Thus
$$
2|R|+1\le e(R)+2t.
$$
Since $2e(R)+2|C|=4|R|+|H|$, the theorem follows.

## Combining the counts

We can also remove trees of low fours in the same step. Suppose
the selected vertices induce trees of fours on $P$ and cycles
as above on $C$, with no edges between the two families. The rows
now use the vertices outside $P\cup C$. For a nonempty family of
cycles at least three vertices remain. A tree needs only one
request. The same count gives
$$
\frac{|P|}{2}+2|C|-4t+2\le |H|.
$$
This is `mixed_count`, multiplied by two in Lean. With no cycles
use [the tree count](TreeCount.lean) directly.

A cycle of length $\ell$ therefore contributes $\ell-4$ beyond
its own order. With cycles alone, the desired $|L|-|H|\le r$
follows whenever
$$
|L\setminus C|\le 2+r+\sum_D (|D|-4).
$$
This implication is [`cycle_balance`](CyclePacking.lean). It is a
sufficient condition, and it need not follow from the Hall argument.
For example, a triangle with six distinct contacts meets the
hypotheses but contributes only two units for three lows.
Isolated lows and low edges earn nothing in this count. The
[unconditional proof](BookProof.lean) still uses critical density.
