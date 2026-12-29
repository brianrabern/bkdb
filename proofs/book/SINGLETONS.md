# More singles than triples

[Colouring theorem](Singletons.lean) · [Why two bits?](ROTATE_PAIRS.md) · [The cut problem](CUTS.md)

Suppose a low edge has six distinct high neighbours. How do they
lie in the high cliques? If the answer is $3+3$, $3+2+1$, or
$2+2+2$, we can handle all such edges **at once**, in any mixture.
There is no independence condition on the requests. High fours
are allowed.

Here and below the lows have degree four, the other vertices have
degree at most five and induce disjoint cliques of order at most four.
We want a four-colouring. Start by writing the high neighbours of
each low in a row.

**Theorem.** Use a [paired plan](ROTATE_PAIRS.md#where-the-rows-come-from)
on every low component admitting one. In each remaining component $D$
take a two-connected set $B$ of lows, allowing a single edge, and two
rows at vertices of $B$ with no low neighbours outside $B$. Cancel
the entries common to the two rows, obtaining a set $R$.

If we can choose these rows in each remaining component so that $R$
is nonempty and meets at least as many high cliques in three vertices
as in one, the graph is four-colourable.

In particular, in a critical core with lows there is **one component**
without a paired plan in which **every** such nonempty difference
has more singles than triples. This includes the possibility that
there is no such difference.

## Proof

Use the four colours of $\mathbb F_2^2$. If a component fails to
extend, its two rows have the same palette and neither has a repeat,
by the [common list lemma](PairRows.lean). Hence each colour occurs
evenly often in $R$. We can settle this component by making the sum
of the colours on $R$ nonzero. And if more than half the entries
of $R$ lie in one high clique, some colour occurs just once whatever
we do. Discard these automatic successes.

Each remaining $R$ has at most six entries, since each of the two
distinct lows has a low neighbour. It has no four in any clique.
It cannot consist entirely of pairs since we used those plans first.
Thus if the singles and triples tie, there must be one of each.
The other entries must form a pair, since a triple alone with a
single would have been automatic.

**What can we still move?** Require a proper colouring of the highs
that settles the paired plans and satisfies $3a\le p$ at each clique,
where $p$ paired requests use the clique and $a$ of them have zero
sum. Such a colouring exists by [rotating the pairs](RotatePairs.lean).
Since $2p\le9$, we have $a\le1$. We may translate the clique by
at least two vectors, including zero. If there is an active pair,
interchange its colours. If $p\le2$, all four translations work.

Take a smallest family $A$ of remaining requests whose sums cannot all
be made nonzero subject to these requirements. Fix a high clique $Q$
meeting some request in $A$ oddly. Of these odd intersections let
$s$ be singles and $t$ triples. By minimality, we can satisfy all
requests in $A$ except possibly those $s+t$. Each of these forbids
just one translation of $Q$, its current sum. All other sums are unchanged.
Consequently
$$
s+t\ge2,\qquad p\le2\ \Longrightarrow\ s+t\ge4.
$$

But $Q$ has at most nine contacts, and distinct requests use different
low components. Thus
$$
2p+s+3t\le9.
$$
For $p\ge3$ this gives $t=0$. For $p\le2$ it gives $s\ge t$, with
equality only for $p=0$ and $s=t=2$.
Summing over the cliques, we have the reverse inequality by hypothesis
on each request. **Every inequality $s\ge t$ is an equality**, and
each request in $A$ has type $3+2+1$.

[Allowed translations](LocalShifts.lean) · [Local count](OddBudget.lean)

**What if all four translations are forbidden?** At a clique $Q$
used oddly the four intersections cost eight contacts. No other
request of $A$ can use it, since an even intersection would cost
at least two more. No paired request uses it either. We can therefore
rotate $Q$ freely before translating.

Write the four forbidden translations as $u_j+v_j$, the sum inside
$Q$ plus the sum outside. Under each of the three rotations $\rho$
the four values $\rho u_j+v_j$ must still be distinct. If $u_j\ne u_k$,
then $v_j=v_k$, since otherwise some rotation takes $u_j+u_k$ to
$v_j+v_k$ and two forbidden values coincide. Hence **if two inside
sums agree, all four agree**. Indeed, the two outside sums then differ
and no third inside sum can differ from both equal ones.

* In a triangle the triples have the same inside sum. But a single
  differs from it by the sum of two distinct colours. Impossible.
* In a four-clique take a single at $x$. Each vertex has just two
  contacts available, so one triple misses $x$. Its sum is the colour
  of $x$, since all four colours sum to zero. Thus all four inside
  sums agree.

**Finish.** At each such four-clique take the local colouring just
found and translate the common inside sum to zero. The choices are
independent, since these cliques meet no paired request. Keep an initial
colouring satisfying the paired requirements everywhere else. In
each $3+2+1$ request the triple and single now contribute zero. The
pair contributes the sum of two distinct colours. This contradicts
the choice of $A$. $\square$

[Four forbidden values](FourForbids.lean) · [Simultaneous recolouring](TightFour.lean) · [Graph application](BalancedRows.lean)

## What this leaves

The same local count also holds without a balance assumption on the
rows. In a minimal obstruction, at least two singles occur at each
clique used oddly. When each outside vertex sees at most one member
of any high four-clique, no difference can meet such a clique in three.
The equality case disappears, and the inequalities above give
$2s\ge3t$ at every clique used oddly. See [OddContacts](OddContacts.lean).

A failed [Hall reservation](HALL_CORE.md) alone need not give a small
cut or an excess bound. The theorem here rules out further configurations
by colouring. It does not yet handle a low edge with six single contacts
in different cliques, nor does it guarantee two usable rows in a general
low component. The [reduction](Singletons.lean) still needs both excess
bounds from [the cut problem](CUTS.md). The unconditional BK proof
continues to use critical density.
