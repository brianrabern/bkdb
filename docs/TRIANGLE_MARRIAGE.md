# Choosing the fourth color by Hall's theorem

Consider the special case of [Conjecture 12.1](HIGH_CLIQUES.md) in
which the lows are independent, the highs form disjoint four-cliques,
and no low sees two vertices of one clique. Each high has two low
neighbors and each low has four high neighbors. With $m$ cliques
there are $2m$ lows.

**Result.** The graph is 4-colorable for $m\le17$. Thus a counterexample
of this form has at least **108 vertices**, up from [90](TRIANGLE_EXCHANGES.md).
There is a sufficient condition at every order in §2. The bound in §5
uses the earlier six-triangle computation and a density theorem.
The general conjecture remains open.

The idea is to give each clique two jobs. It can take responsibility
for one constraint in a three-color problem. Often it can also remove
a constraint by choosing its fourth color. When a matching falls short,
we look for a choice that removes two constraints at once.

## 1. One row per triangle

A row picks a port in each of three distinct triangles. Each port
occurs at most twice. We seek a permutation of the three colors at
each triangle making no row rainbow.

**Lemma.** If each set of rows meets at least as many triangles as
there are rows in the set, there is such a coloring.

Here is a proof independent of critical graph density bounds. Take
a minimal uncolorable set $T$ of rows and a coloring with just one
rainbow row $r$. At a triangle of $r$, either swap of the color
read by $r$ with another color repairs $r$. Each swap must spoil
some other row. The two spoiled rows are distinct. Indeed a newly
rainbow row must have changed its entry to the unique missing color.
If both swaps change its entry, it was the common color being moved
and the new colors are different.

In particular each incident triangle meets at least three rows, since
any row can be made the sole rainbow row. Counting incidences gives
equality throughout. The three rows at a triangle use different ports.
Otherwise two use one port, and the third uses another by the two-use
bound. Make the third row rainbow and swap its color with the unused
port's color.

Call an incidence a *block* if the entry belongs to the equal pair
in a two-color row. At a triangle on the rainbow row, both other rows
block there. We can pass the defect to either of these rows, changing
only readings on the old and new defective rows.

Start with $r$ and visit rows by such passes. For each visited row
keep its own coloring with just that defect, agreeing with the initial
readings everywhere outside the visited set. To add a new row sharing
a triangle with a visited one, use the latter's coloring and pass
the defect. On the **first** visit to a triangle its two other rows
are still untouched. Thus both block there in the **initial** coloring.

At closure let $u$ rows have been visited. Every triangle met by
these rows contributes at least two initial blocks, all on visited
rows. This requires at least $2u$ blocks, but there are at most
$2(u-1)$ since $r$ has none. This proves the lemma.

## 2. Two slots per clique

Mark one high per clique for color four, minimizing the set of
covered lows in cardinality. Write $W$ for this set. A port is
*allowed* if both its low neighbors lie in $W$. Each clique has
at least one allowed port. Call it fixed if it has just one, and
free otherwise. Let $F$ be the number of free cliques.

All choices of allowed marks still cover $W$, by minimality.
Each low in $W$ therefore has a fixed mark. Otherwise each free
clique could independently avoid that low. Here we use the condition
on the neighbors of a four-clique.

Ignore lows with at least two fixed marks. The $U$ lows with
exactly one fixed mark give the *base rows*. A row lists the
three other ports it sees. Counting the ends of fixed marks gives

$$U+2F\le 2m.$$

Each clique has an ordinary slot adjacent to every row listing
one of its ports. A free clique has a second, mark slot adjacent
only to rows listing an allowed port there. We may also preassign
some free marks, deleting every row they cover and removing their
mark slots. Retain the ordinary slots.

**Hall criterion.** If the rows can be matched to these slots,
the graph is 4-colorable. Use the port requested by each matched
mark slot and make arbitrary allowed choices at all unused free
marks. Every row still present is matched to an ordinary slot,
so §1 colors the surviving triangles. A low outside $W$ takes
color four. Every covered low sees a repeated color, hence has
a color left. These choices are independent.

There is slack here. For a row set $X$ let $N(X)$ be its slots.
Write $D=\max_X (|X|-|N(X)|)$. If the graph is uncolorable then

$$D\ge3.$$

Indeed, adjoining $D$ universal slots permits a matching by Hall.
After choosing the marks, any $p$ surviving rows on $t$ triangles
satisfy $p\le t+D$. In a minimal induced non-3-colorable subgraph
of the remaining triangles and row vertices, each surviving row
has all its neighbors. By the [four-critical density calculation](PRIVATE_TRIPLES.md#2-a-small-dense-system-of-triples),
$6t\le4p+2$. The [exhaustive check](TRIANGLE_EXCHANGES.md#verification)
gives $t\ge7$, so $D\ge3$. This applies after *any* preassignments.

## 3. When no pair improves the deficiency

Take an inclusion-minimal set $A$ attaining $D>0$. Count the
cliques meeting $A$ as follows.

* $b$ have both slots present.
* $a$ have a preassigned free mark.
* $r$ have just an ordinary slot and no preassigned free mark.
  This includes fixed cliques and free ones whose entries in $A$
  are all disallowed.

Put $n=|A|=2b+r+a+D$. Each of the $r$ cliques contributes at most
three contacts, one per unmarked port in a fixed clique or at most
two disallowed ports in a free one. Each preassigned clique contributes
at most six. Consequently

$$3n\le8b+3r+6a,\qquad 3D\le2b+3a.$$

In the $b$ cliques call a port repeated if two rows of $A$ use it.
It is allowed. Preassigning it deletes those two rows and spends
one mark slot. Suppose **no** such choice strictly reduces $D$.

Call a proper subset of $A$ tight if its deficiency is $D-1$.
Two tight sets whose union is proper in $A$ have tight union.
This follows from
$$|N(Y\cup Z)|+|N(Y\cap Z)|\le |N(Y)|+|N(Z)|.$$

For each repeated pair $x,y$ there is a tight set missing both
but still using their mark slot $s$. Indeed some set $Z$ avoiding
the pair has deficiency at least $D$ after spending $s$. Its old
deficiency is at least $D-1$. Apply the displayed inequality to
$A,Z$. Their union has deficiency at most $D$, and their intersection
at most $D-1$. Thus equality holds throughout, $Z$ uses $s$, and
$N(A\cap Z)=N(A)\cap N(Z)$. Take $A\cap Z$. The same tight set
also sees the ordinary slot of this clique.

For a row $x$ with a repeated contact choose a largest tight $Y$
missing $x$ and at least one more row of $A$. It sees both slots
at every repeated contact of $x$. Otherwise it also misses the
other row of the pair, and adjoining the preceding tight set gives
a larger tight set still missing the pair. Yet some slot at $x$
is absent from $N(Y)$, since adding $x$ alone cannot attain $D$
on a proper subset of $A$.

Call a row clean if it avoids preassigned cliques and all its
contacts in the $b$ cliques are repeated. Every clean row must
therefore meet one of the $r$ ordinary slots. If it meets only
one, call it pure at that slot. A slot meeting three rows cannot
have two pure rows. For each of the two take the preceding $Y$.
Each misses the slot and therefore all three rows. Their union
is tight and still misses all three. Adding both pure rows costs
only one new slot and attains $D$ on a proper subset.

Thus at most $2r$ rows are clean. Charge each to its ordinary slots,
splitting its unit evenly. A slot with three contacts receives at
most $1+1/2+1/2$ and a smaller slot at most two. Among the $b$
cliques, at least $6b+3D-3a$ contacts occur, so at most
$2b-3D+3a$ occur singly, since each single leaves a port use empty.
At most $6a$ rows touch preassigned cliques. Altogether

$$2b+r+a+D\le 2r+(2b-3D+3a)+6a,\qquad
\boxed{4D\le r+8a}.$$

At equality all $r$ ordinary slots must have three contacts, by
the bound on the number of contacts in the $b$ cliques.

## 4. A restriction on fixed marks

Suppose six free cliques have all four ports allowed. If at most
one further clique is free, the number of fixed cliques contributing
an ordinary contact to any base row is at most

$$2(m-F)-U+2(F-6).$$

In fact $2(m-F)-U$ counts fixed mark ends at lows with more than
one fixed mark. Consider a fixed clique with neither end there.
Its old two ends are base rows, each covered by this one fixed
mark alone among the fixed marks. If it contributes an ordinary
contact, moving the mark to that contact's port adds at most one
new low to $W$. So the free choices cannot all avoid both old
ends, or the move would reduce $|W|$.

The six fully free cliques can each avoid both. The extra clique,
if any, must therefore have every allowed port meeting the two
old ends. Fix one allowed port of the extra clique. Its two ends
can belong to at most two such fixed pairs, since each base row
has a unique fixed mark. This proves the bound.

## 5. Seventeen cliques

Suppose $m\le17$ and the graph is uncolorable. Initially $a=0$,
and the inequalities give
$$3\le D,\quad 3D\le2b,\quad 4b+r+D\le 34.$$
Thus $D\le4$ and $r<4D$. By §3 some pair reduces $D$. The new
deficiency must still be at least three, so the first deficiency
was four, $b=6$ or $7$, and the new deficiency is three.

Use a new minimal maximizing set $A'$ and denote its counts by
$B,r,a$, retaining $b$ for the original count. The first choice
deleted two base rows. A second strict decrease is impossible,
so §3 gives
$$a\le1,\quad 9\le2B+3a,\quad 12\le r+8a,\quad
2B+r+a+5\le U\le34-2F.$$
In particular $a=1$, $r\ge4$ and $B\ge3$.

Here is the comparison between the two sets. At least
$k=\max(0,b-1-B)$ of the old two-slot cliques, apart from
the one just used, no longer have two slots in $A'$. Initially
the $b$ cliques had at most $2b-12$ missing contacts out of $8b$.
At most four contacts of the other cliques were on the two
deleted rows. At most $3(U-|A'|-2)$ are outside $A'$ and
outside the two deleted rows. Contacts of the $k$ cliques
still in $A'$ must be on disallowed ports. Each such contact
in the original set uses a port with a missing use, so there
are at most $2b-12\le2$ of them. If $r=4$ there are none,
since equality in §3 requires three contacts at each ordinary
slot, impossible for a free clique without an eligible contact.
Consequently
$$8k\le (2b-12)+4+3(U-2B-r-6)+2(r-4).$$

For $b=7$ we have $U\le20$, $B\le5$, and the inequality gives
$8(6-B)\le 40-6B-r$, impossible for $B\le5$ and $r\ge4$.
For $b=6$, if $U\le19$ then $B\le4$ and
$8(5-B)\le35-6B-r$, again impossible. Thus $b=6$, $U\ge20$,
and $6\le F\le7$.

When $b=6$ all 48 original contacts were present. All six cliques
therefore have every port allowed. None can contribute a one-slot
unassigned clique to $A'$. By §4, allowing also for the possible
extra free clique itself,
$$4\le r\le 2(m-F)-U+3(F-6)\le3.$$
This contradiction finishes the proof.

## Scope and verification

[TripleMarriage.lean](../proofs/bk9-core/TripleMarriage.lean)
proves §1 and the Hall criterion in §2 on the actual port data.
It constructs the four-color assignment from a plan specifying
allowed marks and the three entries of each row. Preassigned
marks can be represented by singleton allowed sets after deletion
of the rows they cover.

[TripleDeficit.lean](../proofs/bk9-core/TripleDeficit.lean)
checks the uncrossing, the repeated-pair witness, the largest
tight set argument, the exclusion of two pure rows at a slot
of degree three, and the numerical implications under the
stated counts. In that file $d=D-1$ for the tight-set lemmas.

The graph reduction, conversion of incidences into the count
hypotheses, and §4 are paper arguments. The deficiency floor uses
the four-critical edge bound and the earlier finite exclusion
through six triangles. There is no new enumeration.

From `proofs/bk9-core` run

    lake env lean -DwarningAsError=true TripleMarriage.lean
    lake env lean -DwarningAsError=true TripleDeficit.lean

The open step in this approach is to control the cost of many
preassigned cliques. Each can still have six contacts, and the
term $8a$ in §3 grows with each choice. The method does not
yet treat adjacent lows or smaller high cliques.
