# Counting all the fourth-color choices together

**Theorem.** Suppose the highs form $m$ disjoint four-cliques, the
lows are independent, every high has two low neighbors and every low
has four high neighbors in different cliques. The graph is 4-colorable
if $m\le32$. A counterexample in this class needs **at least 198
vertices**, since there are $2m$ lows.

The argument gives two restrictions at every order. The initial Hall
deficiency is at least nine. At a stop the remaining deficiency is
at most one sixth of the number of surviving contacts at spent
cliques. Equality with the number of spent cliques in the obstruction
forces a separate system with all its ports full.
The all-orders coloring problem is open.

This continues [Choosing the fourth color by Hall's theorem](TRIANGLE_MARRIAGE.md).
The two new ingredients are a count using disjoint sets of slots (§3)
and the exclusion of 4-Ore graphs from the equality case of the density
bound (§4). The proof uses earlier finite checks, with scope below.

## 1. The plan

Give one vertex of each four-clique color four. Choose these marks
to minimize the number of lows they cover. Keep the covered set $W$
fixed. A port (vertex of a high clique) is allowed as a mark if both
its low neighbors belong to $W$. A clique is free if it has at least
two allowed ports. Write $F$ for the number of free cliques. The rest
are fixed.

Every allowed choice covers all of $W$, so every low in $W$ has a
fixed mark. Otherwise each free clique could avoid that low. This
uses the hypothesis on distinct cliques. Keep only lows with exactly
one fixed mark. Each gives a row consisting of the other three
ports it sees. There are at most $2(m-F)$ rows, by counting ends of
fixed marks.

The task is to choose the free marks and permute colors 1, 2, 3 on
the remaining triangles. A row is satisfied if a listed port is
marked or if two listed colors agree. This suffices since the lows
are independent and those outside $W$ can use color four.

Assume this task is impossible. Discard rows until the plan is
minimal under row deletion, keeping the allowed sets unchanged.

**Forest observation.** In the incidence graph between fixed cliques
and rows there is no cycle. Indeed, each unmarked port of a fixed
clique occurs at most once, since a disallowed port has a neighbor
outside $W$. Suppose there is a cycle. Remove all rows touching its
fixed cliques, solve the remaining plan, then put the rows back.
Treat a row as a vertex to be colored differently from the listed
ports. If it already sees a free mark, ignore that row. Otherwise
it has a list of colors among 1, 2, 3 of size at least its number
of neighbors still to be colored.

Here are the extension details. Take the triangles of the cycle's
fixed cliques and the active rows touching them. Triangle vertices
have lists of size three and degree at most three. In a component
with a list larger than the degree, color toward that vertex along
a spanning tree, leaving it last. If a cycle row was ignored, every
remaining component has such a vertex, since a break leaves a port
with no incident row. If all cycle rows remain, the triangles and
cycle rows are connected. Through each triangle the cycle uses the
edge between its two incident ports. This edge belongs both to the
triangle and to the longer cycle.

For completeness, the latter configuration suffices directly.
Keep the longer cycle and the third vertex of one of its triangles,
taking a shortest incidence cycle so that there are no other edges
on these vertices. Color the rest toward this subgraph. The remaining
lists have size at least the remaining degrees. An even cycle is
colorable from lists of size two. For an odd cycle with the extra
triangle vertex, color that vertex first. The only way the cycle
could fail is if all lists become the same two-element set. The
extra vertex has at least two choices, and removing two different
colors from a list of size at least three at a common neighbor cannot
give the same two-element set. For an even cycle with the extra
vertex, any first choice works. The cycle assertion follows by
starting at a vertex with a color absent at a neighbor and ending at
that neighbor, or alternating when all lists are the same pair.
This contradicts minimality.

In particular $h>0$ fixed cliques with three contacts each meet at
least $2h+1$ rows. This remains true after any deletions if all three
contacts of each are still present.

## 2. A sequence of strict decreases

As in [the Hall criterion](TRIANGLE_MARRIAGE.md#2-two-slots-per-clique),
each clique has an ordinary slot. Each free clique also has a mark
slot until we spend it. A row is adjacent to the ordinary slots of
its three cliques and to the unspent mark slots at its allowed ports.
Spending a mark deletes the rows it covers and removes its mark slot.

Write $N(X)$ for the slots at a set of remaining rows and set
$$D=\max_X (|X|-|N(X)|).$$
Take an inclusion-minimal maximizer $A$. Call a clique meeting $A$

* **double** if both slots occur in $N(A)$,
* **spent** if its free mark was previously chosen,
* **ordinary** otherwise.

Write $b,a,r$ for the respective counts. Ordinary cliques have at
most three contacts in $A$. In fact an unspent free clique with no
mark slot in $N(A)$ has at most two, one per disallowed port.
A spent clique has at most six. Thus
$$n=|A|=2b+a+r+D,\qquad 3n\le8b+6a+3r.$$

Whenever possible spend a mark at a double clique on a pair of rows
of $A$ using the same port, requiring that $D$ strictly decrease.
Such a port is allowed. Each step deletes two rows and removes
one slot. The surviving part of $A$ still has deficiency at least
$D-1$, so the decrease is exactly one. Continue until no such
step is possible. Throughout, arbitrary choices of the remaining
marks are still insufficient to color the plan.

## 3. The cumulative bound

**Lemma.** At a stop with $D>0$ the spent cliques have at least
$6D$ contacts in $A$. In particular $D\le a$.
If $D=a$, the rows of $A$ meet only ordinary and spent cliques.
Each ordinary clique has three contacts there and each spent clique
has six.

*Proof.* A proper subset of $A$ is tight if its deficiency is $D-1$.
Two tight sets with union proper in $A$ have tight union, by
submodularity of $|N(\cdot)|$. At a double clique any pair $x,y$
using the same port has a tight set missing both rows but seeing
both slots there. This is the [pair witness](TRIANGLE_MARRIAGE.md#3-when-no-pair-improves-the-deficiency).
Indeed a maximizer after the failed move has old deficiency at least
$D-1$. Intersecting with $A$ forces equality in the neighborhood
inequality, retaining the mark slot in the intersection.

Call a row clean if every double clique it meets reads a repeated
port in $A$. This includes rows meeting no double clique.
For a clean row $x$ choose a largest tight set $Y$ missing $x$ and
at least one other row, if possible. Group these rows by their
chosen $Y$, writing $X_Y$ for the group. Put all remaining clean
rows in $U$. By the pair witness, rows of $U$ have only ordinary
and spent contacts.

Charge $X_Y$ to the slots
$$L_Y=N(X_Y)\setminus N(Y).$$

1. **Only ordinary and spent slots are charged.** If either slot
   at a repeated port were missing from $N(Y)$, both users of the
   port would be absent from $Y$. Adjoin their tight witness.
   This gives a larger tight set still missing both.
2. **Different groups charge disjoint slots.** Every slot in
   $N(A)$ has at least two users there, since otherwise deleting
   one row would preserve the maximum. If $Y,Z$ both miss a charged
   slot then $Y\cup Z$ misses all its users, at least two. For
   a slot charged by both groups the union is thus an admissible
   tight set for the charging row of each group. Maximality in
   cardinality gives $Y=Z$. No charged slot meets $U$, since its
   users would have a tight set missing them and another row.
3. **The cost of a group is at most one more than its slots.**
   Adding $X_Y$ to $Y$ gives $|X_Y|\le |L_Y|+1$, with the extra
   unit possible only if $X_Y\cup Y=A$. In that case every user
   in $A$ of a charged slot belongs to $X_Y$.

Write $g$ and $l$ for the numbers of contacts missing from the bounds
three at ordinary cliques and six at spent cliques, respectively. For a
group charging $r_Y$ ordinary and $a_Y$ spent slots, write $g_Y,l_Y$
for the corresponding missing contacts. We claim
$$3|X_Y|\le 3r_Y+4a_Y+3g_Y+l_Y.$$
Only the extra-unit case with $g_Y=0$ needs checking. All $r_Y$
ordinary slots are then fixed and full. The forest observation
gives $2r_Y<|X_Y|$ (also true for $r_Y=0$). Since
$|X_Y|=r_Y+a_Y+1\ge2$, we have $1\le a_Y$ and $r_Y\le a_Y$.
If $a_Y\le2$, any one of the spent slots is missing at least
$6-|X_Y|\ge5-2a_Y$ contacts. Thus $a_Y+l_Y\ge3$ in every case.

Suppose $U$ meets $r_0$ ordinary and $a_0$ spent slots. Its rows
use three contacts each, so $|U|\le r_0+2a_0$. Summing the group
bounds and using disjointness, the number of clean rows is at most
$$r+\tfrac43a+\tfrac23a_0+g+\tfrac13l.$$
At double cliques there are $6b+3D-3a+g+l$ contacts. A port used
just once leaves an unused contact. Thus at most
$2b-3D+3a-g-l$ rows are not clean. Adding and substituting for $n$
gives
$$12D+2l\le 10a+2a_0\le12a.$$
In other words the spent cliques have $6a-l\ge6D$ contacts in $A$.

Equality $D=a$ forces $a_0=a$ and $|U|=r_0+2a_0$. Now $U$ itself
has deficiency $D$, so $U=A$ by minimality. The contact count
for $U$ is exact at every slot. This proves the lemma. □

## 4. Why equality in the four-critical bound is impossible

Here is a separate observation about graphs built from disjoint
triangles and independent row vertices, each row meeting at most
one vertex of any triangle. Label the triangle vertices T and
the others R. Every triangle is all T, no edge is in two triangles,
and every edge outside triangles joins unlike labels.

**Lemma.** Such a graph of maximum degree four cannot be 4-Ore.

In an Ore composition delete the edge $xy$ of $H$ and split the
vertex $z$ of $K$ into two nonempty parts, identified with $x,y$.
Call these vertices the joints. The two sides share just the
joints, which are nonadjacent. Each joint receives at least two
edges from $H$ and at least one from $K$. If the composition has
maximum degree four, so do the two factors. In particular at most
two edges from $K$ arrive at either joint, so $d_K(z)\le4$.
We use that 4-Ore graphs have minimum degree at least three,
immediate by induction.

Consider the following fragments of a 4-Ore graph of maximum
degree four. Require the three label rules above within the
fragment. When passing to either side of a composition, every
triangle using an edge of that side lies entirely in the side,
since the joints are nonadjacent. This remains true when further
splitting a joint or erasing an edge on the other side. The shared
vertices are still independent, and there are no edges between
the two interiors. Thus the label rules pass to the smaller
fragments used below.

Prove these four statements simultaneously.

* **A.** Deleting an edge is impossible.
* **B.** Splitting a vertex into two nonempty parts is impossible.
* **C.** Delete an edge $uv$ with $d(u)=3$ and split the two
  remaining edges at $u$ between separate copies. Then $v$ must
  have label T.
* **D.** Split a vertex into three nonempty parts. All three
  copies must have label R.

Here “impossible” means that the fragment cannot obey the label
rules. In $K_4$ both A and B leave an edge in two triangles.
In C the opposite endpoint belongs to the intact triangle.
In D the three copies are leaves attached to a triangle, so
all three are R.

Now take a composition. For A, the side away from the erased
edge is an intact smaller fragment A or B. In C, if $u$ is
internal to one side the other side is again intact. If $u$
is a joint it originally had two edges from $H$ and one from
$K$. When the erased edge belongs to the $H$ side, the $K$
side is still B, since only one edge of it used $u$. When it
belongs to the $K$ side, that edge was the only one at $u$
on this side. The $K$ side now gives A, with the other joint
playing the part of $z$ and the edge $zv$ gone. In either case
induction excludes the fragment.

For B or D, splitting an internal vertex leaves the other side
intact. When splitting a joint, if either side keeps all its
edges at a single copy, that side again gives A or B. Otherwise
both sides contribute exactly two edges there, separated on
each side. The $H$ side is now C, so the untouched joint is T.
The $K$ side is D, so the same joint is R. This contradiction
completes the induction. The whole $K_4$ violates the triangle
rule, and every nontrivial composition contains A as a side. □

**Strict density.** After arbitrary marks, take a vertex-minimal
induced non-3-colorable subgraph of the triangles and surviving row
vertices. With $p$ rows, $t$ triangles met and $q$ of them contributing
only two ports, the [usual counts](PRIVATE_TRIPLES.md#2-a-small-dense-system-of-triples)
give $n=p+3t-q$, $e=3p+3t-2q$. A 4-critical subgraph is spanning.
By [Kostochka and Yancey, Theorem 6](https://kostochk.web.illinois.edu/docs/submit/cca18y.pdf),
$5n\le3e+2$, with equality only for 4-Ore graphs. Hence
$$6t+q\le4p+2.$$
If $6t=4p+2$, then $q=0$ and the 4-critical subgraph uses every
edge. The entire graph is then of the form just excluded. Thus
$$\boxed{6t<4p+2}.$$

## 5. Consequences at every order and the size bound

At any stage adjoin $D$ universal slots and match the rows by
Hall. Make the choices requested at the mark slots, filling the
others arbitrarily. The surviving rows in the critical subgraph
are matched to ordinary or universal slots, so $p\le t+D$.
The [earlier computation](TRIANGLE_EXCHANGES.md#verification)
gives $t\ge7$. Together with strict density this forces $D\ge4$.

At a stop we have $a\ge D$. Suppose $a=D=4$. The equality
case of §3 isolates $A$. Its ordinary cliques are fixed, since
three contacts are present, and all six remaining contacts at
each spent clique are in $A$. No remaining row outside $A$
can touch those cliques. The outside rows satisfy Hall on their
own slots by maximality of the deficiency at $A$, so §2 of the
[matching argument](TRIANGLE_MARRIAGE.md#2-two-slots-per-clique)
colors them. Consequently $A$ alone is uncolorable.

In its critical subgraph let $c$ count triangles having a
repeated port. Only spent cliques can supply them. Counting
contacts gives $3p\le3(t-c)+6c$, so $p\le t+c\le t+4$.
Strict density and $t\ge7$ leave only $(t,p)=(7,11),(8,12)$.
Both require $c=4$ and every contributing triangle has either
three or six contacts. The [same earlier computation](TRIANGLE_EXCHANGES.md#verification)
excludes exactly these two degree sequences, $6666333$ and
$66663333$. So $a\ge5$.

Let $D_0,b_0$ be the initial values. The number of steps was
at least $a$, since no clique is spent twice. Therefore
$$D_0\ge D+a\ge9,\qquad 2b_0\ge3D_0,\qquad
2m\ge 4b_0+D_0.$$
The last two inequalities count contacts and base rows in the
initial maximizing set, using $b_0\le F$. Thus $b_0\ge14$
and $m\ge33$, proving the theorem.

## Verification and limits

[TripleLedger.lean](../proofs/bk9-core/TripleLedger.lean) checks
the largest-tight-set argument on finite slot neighborhoods,
including disjointness, the local and aggregate inequalities,
the equality test and the numerical deductions from their inputs.
[TripleFragments.lean](../proofs/bk9-core/TripleFragments.lean)
checks the boundary-label induction on decomposition traces and
the strict density deduction given the equality implication.

These are partial formalizations. Choosing the graph data, the
forest observation, the partition of the clean rows and translation
to the aggregate counts, and construction of the decomposition
trace from an Ore graph are on paper. The density theorem is
quoted. The finite checks are separate from Lean. Their scripts,
counts and scope are in [Private triples](PRIVATE_TRIPLES.md)
and [Three paths](TRIANGLE_EXCHANGES.md).

From `proofs/bk9-core` one can check the new files with

    work=$(mktemp -d)
    lake env lean -DwarningAsError=true -o "$work/TripleDeficit.olean" TripleDeficit.lean
    lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DwarningAsError=true TripleLedger.lean' bash "$work"
    lake env lean -DwarningAsError=true TripleFragments.lean

The cumulative count pays for the ordinary cliques even if there
are arbitrarily many of them. Its remaining cost is concentrated
on rows with no tight set missing them and another row. Such clean
rows use only ordinary and spent cliques. The inequality still
allows a stop with $a>D$, and equality at larger $D$ has not been
excluded. This is the outstanding problem even for independent
lows and high cliques of order four.
