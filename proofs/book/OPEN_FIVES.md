# Colour the return

[The two fives](OpenFives.lean) · [Extending the colouring](ClosedArrows.lean) · [The application](AgreeRows.lean)

In the [path argument](CHASE_FIVE.md) we kept reversing paths until
no five-clique remained. What if we arrive at a five and the only
path we can reverse is the one that got us there?

Go back to the reason for putting in the path. We wanted to distinguish
the two rows $xu,yv$ of a low component. In a failed extension they
show the same two **distinct** colours. A repeated colour in either
row works just as well as different palettes.

**Lemma.** Allow two outgoing arrows per vertex. Some arrows are fixed.
The others come in pairs of places at $x,y$, with a choice between
$$
y\to x\to v \qquad\text{and}\qquad x\to y\to u.
$$
Here $x$ and $y$ are distinct, and neither $u$ nor $v$ is one of them.
We can four-colour the vertices respecting every fixed inequality and
preventing every pair of rows $xu,yv$ from showing the same two distinct
colours, provided the fixed inequalities contain no five-clique.

There is **no maximum degree restriction** on the fixed inequalities.
The two outgoing places still have to pay for everything. The targets
$u,v$ may coincide.

**Proof.** Choose paths minimising the number of fives. Take one such
five $W$. Some edge of it needs a path. Say the path is $y\to x\to v$.
Since a five uses all ten of its places internally, $x,v$ belong to $W$.

Reverse this path. The edge $xv$ disappears. At most one arrow leaves
$W$, so [no new five meets it](ChaseFive.lean). Indeed the $k$ vertices
of a five on one shore need at least $2k-\binom{k}{2}\ge 2$ arrows
across whenever $1\le k\le 4$.

By minimality a new five $B$ appears. It uses $yu$, so $y,u$ lie in
$B$. **Keep the original paths.** In their orientation the only arrow
out of $B$ is $y\to x$. The union $W\cup B$ has no outgoing arrow.

Colour $W$ with $x,v$ both zero and the other vertices $1,2,3$.
Colour $B$ with $y,u$ both zero and the other vertices $1,2,3$.
The only original arrows allowed to fail are $y\to x\to v$,
and the row $yv$ now has a repeat.

Take a largest union of disjoint sets coloured this way. A five meeting
the union lies in it, by the cut count. A five $W$ outside has its
partner $B$ outside too. Indeed $y$ is outside since it points into $W$.
Reversing the path changes no arrow from the union. So the new five
containing $y$ misses the union. This contradicts maximality.

To finish, repeatedly set aside any remaining vertex with at most one
incoming arrow from the remaining vertices. We can put it back in
reverse order, since at most three colours are forbidden. When we
stop, every remaining vertex receives at least two arrows. Every
outgoing arrow therefore stays among the remaining vertices. Their
graph has no five, and [Brooks gives four colours](TwoSlots.lean).
Indeed a 5-critical subgraph would have at most twice as many edges
as vertices, so it would be 4-regular and hence a five. $\square$

## Combining two ways to settle a component

Let $G$ have maximum degree five. The lows have degree four and the
remaining vertices, called highs, induce disjoint cliques. Use either
line of the table.

| Largest allowed high clique | $m$ |
| --- | --- |
| three | 3 |
| four | 4 |

**Theorem.** We can four-colour $G$ if each component $D$ of the lows
passes either test below. Make the choice separately at every component.

* **Agreement.** Some set $U$ of at least two highs sends at least $m$
  edges into $D$. In any failed extension over $D$ all of $U$ would
  have the same colour.
* **Rows.** In a two-connected set $B\subseteq D$ choose $m$ lows
  having no low neighbours outside $B$. Their high neighbourhoods
  are pairwise disjoint two-element sets.

For example, take rows $ab,ac,ad$ in one block. In a failed extension
$b,c,d$ agree. They pay for one comparison with their three contacts.
The same works for $ab,ab,ac$, since $b,c$ have three contacts between
them, and for $ab,bc,cd$, using $a,c$. In general we can cancel a common
part of the rows leaving one entry in each. See [cancel](AgreeRows.lean).
For a [tree of low fours](FOURS.md) take all its contacts if there
are at least two. At least four edges leave the tree.

**Proof.** A blocked component has identical palettes without repetitions
at the selected rows, by the [common list argument](ContactMix.lean).
We ask that each agreement set receive at least two colours and that
at each row component some two rows fail this test for blockage.

Use the following fractional assignment to the two places at each high.

* Each old high edge pays half at each end.
* Each agreement set buys one place among its members. Charge at most
  $1/m$ per edge from a member to its low component.
* Each of the $m$ rows pays $1/m$ at each end and puts the balance
  into a bin with $m-2$ places private to its component.

The load on a high with $d$ high neighbours is at most
$$
d/2+(5-d)/m\le 2.
$$
[Hall](MixedHall.lean) rounds the assignment. At each row component we
get real places on at least two distinct rows. Use these for a path.

An old edge or a two-member agreement set forces a particular comparison.
Could these comparisons alone contain a five $W$? Its ten pairs would
use up the whole fractional budget there. Thus each member attains
equality above, so $d=m-1$. No old edge can leave $W$, since it would
take half a place away from the ten pairs. Hence $W$ consists of whole
high cliques of order $m$, impossible since $m$ does not divide five.

For a larger agreement set aim its reserved arrow at any other member.
Minimise the number of fives among the old and agreement arrows. Any
five still present uses one of these flexible arrows. Change just its
head. This destroys the five and can create none, by the same cut count.
[Lean](MixedSlots.lean)

The lemma now applies. Extend over each low component. $\square$

The [critical consequences](AgreeRows.lean), now allowing shared entries, are
`three_or_agree` and `four_or_agree`. In particular the *same* component
must defeat both tests. The [general theorem](BundleRows.lean) uses
local inequalities in place of the high clique hypothesis.

## The gap

In the first line of the table, $ab,ac,de$ only forces $b,c$ to agree,
with two contacts between them. The rows $ab,ab,cd$ do not even force
that agreement. Neither configuration has three disjoint rows.
The [common-head argument](FORK_ROWS.md) handles these last two
patterns in Lean. A low edge with rows of three is another obstacle. The
[excess bounds](CUTS.md) remain open by this route. The unconditional
BK proof still uses critical density.
