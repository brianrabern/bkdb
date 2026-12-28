# One agreement for two

Take two partial repairs as in [the splice problem](PERSISTENT.md).
Can we change one agreeing row to make two differing rows agree?

* **Yes, locally.** If the same row supports unique vetoes at two
  different cliques on one side, the trade works unless a 4- or
  6-cycle passes through that row in the remaining incidence graph.
* **No uniform bound.** For every $k$ there is a fully occupied,
  colorable instance with just two disagreements where even settling
  **one** requires changing at least $2k+2$ previously agreed values.

Here we count an old agreement as *reopened* when we change its
value on either side. It may end up agreeing in a new color. Counting
only final disagreements would miss the issue, since in a colorable
graph we could take the same full solution twice.

## The trade

Fix a permutation on one four-clique $Q$. Choose distinct low contacts
$x,y$ there. On one side enforce all its restrictions except the one
at $x$, and on the other side omit just the one at $y$. The remaining
cliques can choose their permutations independently on each side.
Use the bipartite incidence graph between low rows and these remaining
cliques. An edge means the row meets the clique.

Hold the low colors on one side fixed. If a port has the same color
in every legal permutation of its clique, it vetoes that color at
each row there. A veto of $a$ at a differing row $u$ is *unique*
if both lists allow $a$ and this is its only veto across both sides.

Consider a clique with two fixed ports of colors $a,b$. The other
two ports each see the pair $a,b$. If the first fixed port has a
unique veto at $u$, mark the row of color $a$ at each free port.
We say it supports the veto. Recall the
[rotation](PERSISTENT.md#releasing-a-color) that releases $a$ when
either supporting row changes.

**Lemma.** Let $v$ be an agreeing row marked by two different cliques
$q,r$ on the same side. Unless $v$ lies on a 4- or 6-cycle, we can
change $v$ on that side alone and make two new agreements in its
old color. All other low rows stay put.

*Proof.* Write $a$ for the old color of $v$ and $u,w$ for the rows
whose vetoes it supports. They are distinct by uniqueness, since
both vetoes concern $a$. At $v$ neither $q$ nor $r$ vetoes any
color. Its list has size at least its remaining degree. Thus we can
change $v$ on this side.

This frees $a$ at $u$ through $q$ and at $w$ through $r$. Another
clique meeting $v$ and either beneficiary would give a 4-cycle.
So both beneficiaries can use $a$ individually. They could already
do so on the opposite side.

If $u,w$ meet in a third clique $p$, we have the 6-cycle
$v,q,u,p,w,r,v$. If they meet in $q$ or $r$, we have a 4-cycle.
Otherwise the two changes can be made together on both sides. □

The proof gives a more flexible test. The beneficiaries may share
a port, since they are to receive the same color. Other cliques shared
by the supporting row and a beneficiary are harmless when they have
two fixed ports on the moving side. The rotation cannot introduce
a new veto of $a$ there. In particular the short cycles in the lemma
are necessary for interference, and their presence alone does not
establish it.

### Counting the possible trades

Suppose all ports have two contacts and all $n$ lows have four
contacts in distinct cliques. Let $h$ count agreements and $s$ count
low rows on at least one 4- or 6-cycle of the remaining incidence
graph. If the pair is stable under [edits on two differing rows](PERSISTENT.md#a-two-row-improvement-theorem)
and no such trade works, then

$$n \le 4h+3s+4.$$

Indeed on either side a row outside the short cycles receives at
most one mark. For an agreement use the lemma. For a disagreement
use the [crossing lemma](PERSISTENT.md#releasing-a-color). The
remaining rows receive at most four marks each per side. Thus the
total $M$ is at most $2n+6s$. With $m=n/2-1$ remaining cliques, the
previous veto count gives

$$8(n-h)-16\le W\le 8m+M\le 6n+6s-8.$$

This gives the bound. In particular, with incidence girth at least
eight, we can reach at least $(n-4)/4$ agreements by repeating the
two kinds of edits. Each successful edit strictly increases the
number of agreements. For graphs with many short cycles one can
still use the [earlier bounds](PERSISTENT.md#counting).

[Trade.lean](../proofs/bk9-core/Trade.lean) proves the general trade,
the short-cycle lemma and the count. The count allows lists of size
at least the remaining degree, with at most eight excluded (row,
color) pairs in their union of exclusions.

## Why no fixed number of old values suffices

Here is a construction with two low rows $x,y$ on the same port of
$Q$. All other low rows agree in our two repairs. A full coloring
exists. Even if we change the permutation of $Q$, the minimum number
of old agreements we have to reopen grows without bound.

### Start with four cliques

Use the colors $0,1,2,3$. In each line the four columns are ports.
Each digit is a separate low row in its indicated old color. Only
$x,y$ occur more than once.

| Clique | Port 0 | Port 1 | Port 2 | Port 3 |
|---|---|---|---|---|
| $Q$ | $xy$ | 00 | 00 | 00 |
| $P$ | $x0$ | $y0$ | 11 | 11 |
| $S$ | $xy$ | 22 | 22 | 22 |
| $T$ | $xy$ | 33 | 33 | 33 |

Give $(x,y)$ the colors $(0,1)$ in the first repair and $(1,0)$
in the second. In both put color 0 at port 0 of $Q$. The only conflict
on each side is its own contact there. At $S,T$ use 2 and 3,
respectively, at port 0. At $P$ put 1 on the port of whichever of
$x,y$ has color 0, put 2 on the other, and use 0 and 3 on the last
two ports.

Group the digit rows into equal pairs as displayed, pairing the two
zeros of $P$ together. We call these the boundary. Both rows of at
least one boundary pair must change in any full solution.

Indeed, if either $x$ or $y$ gets $c$ in $\{0,2,3\}$, the corresponding
clique has to put $c$ somewhere other than port 0. Both old copies
there must change. Otherwise $x,y$ both get 1, forcing 1 onto one
of the last two ports of $P$ with the same consequence.

The starting piece is colorable. Give $x,y$ color 1, change the
first pair of ones at $P$ to zeros, and color $P$ in order $2,3,1,0$.
The colors within each boundary pair still agree.

### Add a layer

For each boundary pair of old color $a$ add three cliques, one for
each $d\ne a$. Use the pair on port 0. Fill each other port with a
new pair of old color $d$. These new pairs form the next boundary.

Both old repairs extend by putting $d$ on port 0. Every old boundary
row now has degree four. In any full coloring, when an old boundary
row changes from $a$ to $d$, the clique for $d$ has to put $d$ on
a new port. This forces both rows of a new pair to change. Thus
after $k$ layers we have at least $2k+2$ changed agreements, two
at each level including the starting piece.

Colorability persists. In the full coloring of the preceding piece
each old pair agrees in some color $b$. Choose any $e\ne b$.
Color port 0 and all six new rows with $e$, using the other three
colors on the other ports. This keeps the new pairs equal.

### Fill the unused contacts

Only the final boundary rows still have degree one. Take four copies
of the piece indexed by $i=0,1,2,3$. In the first keep the two
repairs. In the others use the full solution on both sides, adding
$i$ to every color modulo four.

For each boundary pair add three cliques, each reading that pair
in copy $i$ at port $i$. Choose a color $b$ different from the
pair's old color and its color in the unshifted full solution.
Use $b+i$ at port $i$ of each added clique. This works for both
repairs and when we put the full solution in the first copy too.

Now each port meets two lows, each low meets four distinct cliques
and all but $x,y$ agree. The first copy alone gives the lower bound.
If the new repairs use the same permutation at $Q$ and agree at
either $x$ or $y$, the side allowed to violate that contact is
already a full solution. Hence it pays the whole cost.

[Layer.lean](../proofs/bk9-core/Layer.lean) checks the starting piece,
the induction and the lower bound. [CloseLayer.lean](../proofs/bk9-core/CloseLayer.lean)
checks the completion, degrees, colorability, exact defects and
unbounded cost, including the last implication in `merge`.

### Distinct low neighborhoods

In the Lean construction some pairs of lows have identical neighborhoods.
Here is a variation without those pairs. This part is a paper argument
with a [checked generator](../research/blockers/reopen.py).

Use the same start. This time attach the three new cliques separately
to **each row** of the boundary. At port 0 put the old row and a fresh
mate of its old color. The other six rows are as before. All seven
fresh rows belong to the next boundary.

Now each changed boundary row forces two distinct changes in the next
layer, and different parents have disjoint children. The number of
old agreements that must change is at least
$$2+4+\cdots+2^{k+1}=2^{k+2}-2.$$

This is attained. Start with the two changes at $P$. If a parent
changes from $a$ to $d$, keep its fresh mates unchanged. In the
clique for $d$ change just the pair at port 1 from $d$ to $a$.
Give that port color $d$, give port 0 a color outside $a,d$, and
split the remaining colors between the other ports. All other new
cliques can keep their initial permutations.

Finish with eight copies, shifting the full colorings of copies
$2i,2i+1$ by $i$ modulo four, except that copy 0 also carries the
repairs. For each individual final boundary row introduce three
cliques with its copies $2i,2i+1$ together at port $i$. The same
choice of $b+i$ works. Distinct final boundary rows in one copy have
different added cliques. Corresponding rows in different copies
have different original cliques. Internal rows other than $x,y$
have their own three later cliques, and $P$ distinguishes $x,y$.

The generator checks degrees, distinct low neighborhoods, both
single-edge defects and a full coloring attaining the bound at
depths zero, one and two. The lower bound follows from the argument
above, independently of those tests.

### Scope

These examples are colorable. They obstruct a local strategy starting
from a prescribed pair. They do not disprove [Conjecture 12.1](HIGH_CLIQUES.md)
or rule out choosing the repairs together from the start. The bound
concerns the total number of old values changed, with no claim here
about simultaneous blanks. [The follow-up](WIDTH.md) shows that
one blank suffices for the paired construction.
