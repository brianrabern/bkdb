# A walk that survives every clique permutation

A [splice](FORK.md#putting-the-branches-together) can fail for a
surprisingly simple reason. Two rows need the same color and a third
row, on which the repairs agree, prevents them from using it together.

Here is a fully occupied example. It even resists arbitrary changes
to the differing rows alone. After the example we prove a bound on
the number of agreements forced by stability under two-row changes.
[Conjecture 12.1](HIGH_CLIQUES.md) remains open.

## Eight rows

Each column is a port of a four-clique. An entry such as $07$ names
two low rows, 0 and 7. Every low meets all four cliques, once each.

| Clique | First port | Second | Third | Fourth |
|---|---|---|---|---|
| $Q$ | 01 | 23 | 45 | 67 |
| $P$ | 07 | 13 | 26 | 45 |
| $S$ | 07 | 16 | 25 | 34 |
| $T$ | 06 | 17 | 25 | 34 |

Color $Q$ in order with $0,1,2,3$. We need both rows 0 and 1 to
avoid color 0. The two repairs below each do half the job. The
eight-digit word gives the low colors in row order. The last three
columns give legal port permutations.

| | Lows | $P$ | $S$ | $T$ |
|---|---|---|---|---|
| $A$ | 10223312 | 0132 | 3201 | 2301 |
| $D$ | 01223312 | 1032 | 3201 | 2301 |
| Solution | 11023312 | 0321 | 0321 | 0321 |

**Keep the six agreements.** The last two ports of each of $S,T$
see 2 and 3. Their first two ports must therefore use 2 and 3.
Row 7 forces these to occur in opposite orders. So rows 0 and 1
must both use color 1 to satisfy $Q$. Now the first three ports of
$P$ all see the pair 1,2. That leaves only two colors for three ports.

Consequently for *every* choice of witnesses for $A,D$ there is a
directed walk from row 0 to row 1. Otherwise the splice test would
give just the impossible assignment. Since links only join differing
rows, there must even be a direct link. Choosing new low colors on
the two differing rows cannot help either.

**Reopen one agreement.** Change row 2 from 2 to 0. The last line
of the table works. Thus the example refutes the proposed escape by
clique permutations alone, even with all degrees exact. It is colorable.
The displayed pair is as close as possible with the six agreements
frozen, and is not globally closest.

[Persistent.lean](../proofs/bk9-core/Persistent.lean) verifies the
incidences, both repairs, impossibility with the six rows fixed,
the walk for arbitrary witnesses, and the solution.

## A two-row improvement theorem

Start with $n$ independent low rows, each meeting four distinct
four-cliques. Each port meets two rows. Remove one clique $Q$ and
fix its permutation. Pick two distinct contacts $x,y$ of $Q$.
In the first problem enforce all restrictions of $Q$ except the one
at $y$. In the second omit just the one at $x$. Assume we have a
solution on each side. This is automatic if deletion of either
contact edge permits a coloring, by renaming colors to align $Q$.

Call the pair **stable** if changing the colors of at most two
differing rows cannot make one of them agree while retaining both
solutions. Each side may choose its own new colors, and all remaining
cliques may be recolored. Equal rows stay fixed.

**Theorem.** Write $h$ for the number of agreements. Every stable pair
satisfies
$$n\le 23h+4.$$
If any two of the remaining cliques meet at most one common row, then
$$n\le 7h+4.$$

Thus below either applicable bound we can find an improvement by trying
pairs of rows. It suffices to test the affected cliques separately.
Repeating increases the number of agreements strictly until we reach
a stable pair. This does not guarantee agreement everywhere.

Here is the argument. The notation also covers arbitrary lists on
the two sides, provided each list has size at least the remaining
row degree and together the lists exclude at most eight distinct
(row, color) pairs. There are $m=n/2-1$ remaining cliques.

### What forces a color?

With the low colors fixed on one side, a port is *fixed* if every
legal permutation gives it the same color. Then the clique vetoes
that color at each of the port's rows. If a listed color has no veto
at a row, we may use it. Choose independently at each incident clique
a permutation avoiding that color at the row's port.

At a differing row, every color on both lists must have a veto on at
least one side. Otherwise we could make the row agree. Call a veto
*unique* if it is the only veto across both sides for such a color
at a differing row.

By the [cycle argument](FORK.md#a-minimal-set-of-erasures), at most
two ports of a clique are fixed. When two are fixed, say $i,j$ with
colors $a,b$, each of the other two ports sees precisely $a,b$.
Call these two ports free. If a row at $i$ has a unique veto of $a$,
mark the row of color $a$ at each free port. Do the same for $j,b$.
Each mark belongs to one clique on one side. We count it only once
even if both rows at the fixed port have unique vetoes.

### Releasing a color

Suppose a row $v$ on a free port $k$ changes from $a$ to any other
color. We can now put $a$ at $k$. Indeed, if $i$ can take one of
the two colors outside $a,b$, arrange that color at $k$ and swap.
Otherwise $i$ can take $b$, since each port has at least two options.
Then $j$ can take a color outside $a,b$, since otherwise $i,j$
could have swapped before the change. Pass that color to $j$, give
$i$ color $b$, and put $a$ at $k$.

This releases $a$ at $i$. Moreover the change cannot create a new
veto of $a$ anywhere in a clique with two fixed ports. On a free
port the preceding rotation keeps $a$ available there, and we can
also put either surviving outside color there. On a fixed port
any permitted change preserves every old permutation.

**Crossing lemma.** Suppose a differing row $v$ carries marks from
two cliques on the same side. For *each* such mark at a clique $q$,
some other clique on that side with at most one fixed port shares
$v$ and another row $u$ with $q$.

*Proof.* The two free ports give $v$ two incident cliques vetoing
nothing there. The degree bound on its list leaves an alternative
to its old color $a$. Make this change. For the chosen mark let $u$
be the row whose unique veto of $a$ caused the mark. The rotation
above releases $a$ at $u$. On the other side it was available all
along. If we cannot make $u$ agree in color $a$, some new veto must
have appeared. Only a clique meeting both $u,v$ could supply it,
and a clique with two fixed ports cannot. □

### Counting

Count a clique separately on each side. Let $t$ count the copies
having at most one fixed port, and $M$ the marks on all copies.
Give each veto weight one and each unique veto one extra. Write
$W$ for total weight. Every common listed color at a differing row
gets weight at least two. A copy supplies at most eight, or at most
four if counted in $t$. Thus
$$8(n-h)-16\le W\le 16m-4t,$$
so $t\le 2h$.

A second bound is $W\le 8m+M$. Indeed each copy supplies at most
four ordinary vetoes, and the extra weights at either fixed port
are covered by the two marks of its color when there are two fixed
ports. Copies with fewer fixed ports already have weight at most four.

On each side an agreeing row carries at most four marks. A differing
row carries at most one unless it meets a copy counted in $t$, by
the crossing lemma. In that event it carries at most three. Each
exceptional copy meets at most eight rows. Hence
$$M\le 2(n-h)+8h+16t.$$
Without shared pairs the last term vanishes. Combining the estimates
gives $2n\le 14h+8+16t$, as required. □

[Pressure.lean](../proofs/bk9-core/Pressure.lean) proves the rotations
and release of a unique veto. [Marks.lean](../proofs/bk9-core/Marks.lean)
proves the crossing lemma, the counts and both improvement bounds for
the list formulation. Translating an edge deletion to the two lists
and the iteration of the improvement are the paper deductions above.

The question left by the example is how to choose which agreements to
reopen. The crossing lemma identifies a place to look when two marks
coincide. It does not require such a coincidence in every stable pair.
