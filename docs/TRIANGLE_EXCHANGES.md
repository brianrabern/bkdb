# Three paths around a rainbow triple

Consider disjoint triangles with some additional triples. Each triple uses
one vertex from each of three distinct triangles. Call a triangle vertex a
*port* and a specified triple a *row*. We want a permutation of the colors
on each triangle such that no row gets three different colors. The
[reduction from Conjecture 12.1](PRIVATE_TRIPLES.md) gives at most two uses
of any port. The first two arguments here need no such bound.

[Breaking one of the three paths](TRIANGLE_SWITCHES.md) proves a
two-defect repair criterion in Lean and checks that three component
swaps suffice from every one-defect coloring through five triangles.

## Fix one color

Choose a red port in each triangle. A row with no red or at least two reds
takes care of itself. In a row with exactly one red the two other ports must
agree. Draw an edge between their triangles, recording the ports it uses.
Keep parallel edges.

**Test.** The choice of reds extends if and only if on every cycle the
number of triangles where the cycle changes ports is even.

To see this, number the two remaining ports of each triangle 0 and 1.
A bit $x_i$ says which port of triangle $i$ is blue. An edge recording
ports $a,b$ at $i,j$ requires

$$x_i + x_j = a + b \pmod 2.$$

Adding round a cycle gives the test. Conversely start with an arbitrary bit
in each component and propagate on a spanning tree. The cycle test verifies
every remaining edge, including a parallel edge. In particular a choice
giving a forest suffices.

## Let the fixed color vary

Suppose a coloring has just one rainbow row $r$. For each color $z$ form
the graph above, holding $z$ fixed and **omitting** $r$. All its edges
join ports of equal color. Each other row supplies at most one edge in
all three graphs combined. Indeed a monochromatic row supplies none,
and a two-color row supplies an edge only for its singleton color.

**Three paths.** If the system is uncolorable, then for each pair of
triangles of $r$ there is a path between them in the graph for the third
color. The three paths use disjoint sets of rows, though they can share
triangles.

*Proof.* Otherwise interchange the two nonfixed colors in the component
of one endpoint. All the recorded equalities survive. The two endpoints
of $r$ now agree. □

In a finite row-minimal counterexample, this applies to **any** row.
Delete it, solve the rest, and restore it. A useful extra restriction is
that the path, closed with the deleted edge, must change ports an odd
number of times. The defective edge is the only failed parity equation.

The same picture describes which rows can inherit the defect with the
fixed color unchanged. A good row can become the sole rainbow row exactly
when its edge belongs to every path between the two endpoints in the
graph with $r$ omitted. Indeed, switching on a set of triangles toggles
precisely the cut edges in the graph with $r$ included. Such a cut must
contain the defective edge and just one further edge. Conversely, delete
the further edge and switch the component of the first endpoint in the
graph without either edge.

[TripleKempe.lean](../proofs/bk9-core/TripleKempe.lean) proves the component
exchange and forced reachability for an arbitrary pair, that a rainbow row
supplies no link, and uniqueness of the label of a linking row. The parity
test and defect transfer above are paper arguments.

## How many colorings leave just the one defect?

There is a quantitative consequence at every order. Suppose the system
is finite, uncolorable and minimal under deletion of rows. Let $t$ be the
number of triangles and $p$ the number of rows. For **each** specified row
$r$, the number $N$ of colorings satisfying all other rows obeys

$$N\ \ge\ \frac32\,2^{2(3t-p+1)/3}.$$

In particular, if each port occurs at most twice, $p\le2t$ and the
exponent is at least $2(t+1)/3$.

*Proof.* For any such coloring $f$, let $n_z(f)$ count the colorings among
the $N$ with exactly the same placements of color $z$. The bit equations
with $r$ omitted have a solution, so they have exactly one free bit per
component, including isolated triangles. Thus $n_z(f)=2^{k_z}$ for $k_z$
components. In the three graphs combined there are at most $p-1$ edges,
so $k_1+k_2+k_3\ge3t-p+1$.

Now fix two colors $x,y$. The sum of $n_x(f)n_y(f)$ over $f$ counts
ordered pairs of colorings, each at most once, since the placements
of two colors determine $f$. In any counted pair, the first coloring's
$x$ and the second coloring's $y$ must occupy different positions in
$r$. Every one of the $N$ colorings is rainbow there, and each color
occurs equally often at each position by symmetry. The sum is therefore
at most $2N^2/3$.

Sum this upper bound over the three color pairs. On the other hand, for
each $f$ the three products have geometric mean at least
$2^{2(3t-p+1)/3}$. The arithmetic mean is at least as large. Dividing
by $3N$ proves the bound. □

This count is a paper argument. It shows why a putative minimal obstruction
must have many ways to put the unique defect on any prescribed row.

## Six triangles

**Finite result.** If every port occurs at most twice, a counterexample
needs at least seven triangles. This is a graph argument with exhaustive
computation.

For clarity, build a graph from the triangles by adding one independent
vertex per row, adjacent to its three ports. A proper 3-coloring exists
exactly when the rows can avoid a rainbow. If this fails take a smallest
induced subgraph that fails. Its minimum degree is at least three. Each
surviving row vertex keeps all three neighbors, and a triangle that meets
the subgraph retains at least two ports. Just as in
[the density calculation](PRIVATE_TRIPLES.md#2-a-small-dense-system-of-triples),
if $t$ triangles and $p$ row vertices survive, then

$$3\le t,\qquad 6t\le4p+2,\qquad p\le 2t.$$

Each surviving triangle has between three and six occurrences. At degree
three all three ports occur. An unused port can always be restored when
assigning a permutation. The earlier check handles $t\le5$.

With six triangles, add rows as long as three different triangles have
available ports. Such an addition only makes the task harder. A triangle
of degree three after the additions already had degree three and still
uses three distinct ports. At termination at most two triangles have
positive deficits from six. Each deficit is at most three and their sum
is a multiple of three. This leaves exactly the first four lines below.
Every assignment in those lines admits the required coloring.

## Consequence for the original four-cliques

Recall the special case where all highs form disjoint four-cliques, the
lows are independent and every low sees at most one high from each clique.
Write $m$ for the number of four-cliques. In the residual graph let $c$
count triangles having some port used twice. The previous argument gives

$$p+4c\le 2m,\qquad p\le t+c,\qquad 7t\le4m+5.$$

Suppose $m\le14$. Then $7\le t\le8$. Hence $p\ge10$ and $c\le4$.
For $t=7$ we have $p=10$ or $11$. For $t=8$ we have $p=12$.
Triangles outside the $c$ each have degree three. Distribute the
$3(p-t)$ extra occurrences among the $c$, with one to three extras apiece.
The sequence $6663333$ was already excluded by the earlier check. The last
four lines of the table cover the rest.

Thus this special case is 4-colorable through fourteen four-cliques.
Any obstruction has at least **15 four-cliques, 60 highs and 30 lows**.
The conclusion uses the argument and computations in both notes. Neither
the general triple question nor Conjecture 12.1 is settled.

## Verification

First run the checks in [the earlier note](PRIVATE_TRIPLES.md#reproduction-and-scope).
From the repository root, with assertions enabled, run

    (cd proofs/bk9-core && lake env lean TripleKempe.lean)
    cd research/blockers
    work=$(mktemp -d)
    c++ -O3 -std=c++17 triangle_extensions.cpp -o "$work/check"
    for t in 6 7 8; do
        python3 triangle_instances.py "$t" > "$work/$t" || exit 1
        "$work/check" "$t" < "$work/$t" || exit 1
    done

The [generator](../research/blockers/triangle_instances.py) uses the same
independent count of labeled row sequences as the earlier check. Each digit
in the table gives the degree of a triangle. The columns count orbits of
row multisets under triangle permutations, before assigning ports.

| Triangles | Degrees | Incidence orbits |
|---:|---|---:|
| 6 | 666633 | 102 |
| 6 | 666654 | 837 |
| 6 | 666663 | 133 |
| 6 | 666666 | 132 |
| 7 | 6654333 | 10,984 |
| 7 | 6555333 | 4,831 |
| 7 | 6666333 | 2,092 |
| 8 | 66663333 | 48,641 |

The totals (triangles, incidence orbits, port assignments) are
6 / 1,204 / 7,330,095,000, then 7 / 17,907 / 684,115,875 and
8 / 48,641 / 2,462,450,625. These last two searches cover only the
listed sequences. The generator verifies the labeled counts before
exiting successfully. A prefix of a lexicographically minimal sorted
multiset must be minimal under the same relabelings, so we can reject
nonminimal prefixes early.

The [C++ checker](../research/blockers/triangle_extensions.cpp) leaves
triangle 0 until last. Its six occurrences can be paired in 15 ways.
For each assignment of ports elsewhere, try permutations on the other
triangles, fixing the colors of triangle 1 by symmetry. Skip any that
already make a rainbow. On each of the six rows touching triangle 0,
the other two ports either agree or exclude exactly one color. A table
indexed by these six restrictions records which pairings admit at least
one permutation. Take the union over the tried colorings until all 15
pairings have witnesses. Different pairings may use different witnesses.
The shuffle only changes the order of trials. All failures would be
reported with their incidence rows and partial assignment.

[PrivateTriples.extended_bound](../proofs/bk9-core/PrivateTriples.lean)
checks the last inequality given the density and incidence counts and
the finite exclusions. The enumerations are outside Lean.
