# Where the exchanges come from

**Later reduction.** [Reading the labels from one partition](CARRIERS.md)
constructs the labels and proves the large-carrier count.
[Count the vacancy twice](VACANCY.md) handles five and six with a
uniform score. [`SuppliedInput`](Supplied.lean) gives the remaining
hypotheses without assuming vacancy routes.

Fix the restrictions on full partitions, such as anchors, before
prescribing any holds. For the ordinary free releases the following
argument replaces the vacancy sum in [Wang, Lemma 5.6](https://arxiv.org/pdf/2612.33470v1)
by an orientation in a single full partition. The balancing objective
is the unmarked case of his (8).

**Theorem under local hypotheses.** In every minimizing partition,
at a free release with label of order $s$ and $d$ indices, $s+d\le8$,
the eligible pool on the support side has size at least
$p+7-s$, where $p$ counts the private vertices on the releasing side.
The same partition minimizes after any of these exchanges.
See [Rows.supply](Supply.lean) and [Frame.local_of_geometry](Initial.lean).
The hypotheses on labels and moves are detailed below.

## The count

Write $X$ for the release side and $Y$ for the support side of a
label. The label has carrier $C$ of order $s$ and four occupants on
$Y$. A vertex is private to this label if its index is assigned to
this label. A split label has two indices. Write $p,q$ for the
private counts on $X,Y$ respectively.

Minimize the sum of the positive parts of $p+7-s-q$. This can be
computed just by tracking the private vertices on their release sides,
since $p+q$ is fixed.

Suppose a free release at $i$ has positive summand. Vacate the
releasable vertex. For each mobile vertex shared by two labels, draw
one arrow from the label it occupies to the other. Use the original
full state for this orientation. There are two kinds of label.

* **Open.** A private vacancy here can be filled. The four occupants
  are private, tails of arrows, or fixed exceptions. Each fixed
  exception costs a distinct nonprivate place outside the four that
  is not already a head of an arrow. An anchored tip with its missing
  mate is the intended example.
* **Closed.** The number of incoming arrows is at most the number
  leaving. The proof of the tight case is below.

At an open label let $a,b$ count arrows out and in, and $f$ the fixed
exceptions. The two sides give

$$4 \le q+a+f, \qquad p+b+f \le s-4.$$

Subtracting the common allowance gives the key inequality

$$p+8-s-q \le a-b.$$

The starting label is open and sends out more arrows than it receives.
Every arrow is counted once at each end. Some label $j$ therefore
receives more than it sends. It is open and satisfies

$$q \ge p+9-s.$$

Fill there. The private counts on release sides fell by one at $i$,
rose by one at $j$, and stayed fixed elsewhere. Indeed an intermediate
exchange never moves a private vertex on its release side. Thus the
summand at $i$ decreases, while the one at $j$ is still zero even
after the increase by two inside its positive part. This contradicts
minimality. ∎

The proof never counts the singly incident mobile vertices. It only
needs two fillings with the same private vertices remaining on their
release sides after deletion. [Routes.lean](Routes.lean) proves this
invariance along a sequence of exchanges and proves that the legal
final insertion gives a filled primary minimum.

## The tight closed case

A closed carrier has at most six members and at least four occupants.
If a shared member is away, some occupant is mobile. Thus the only
possible violation is a six with two away and just one mobile occupant.

Take an exchange between $v,w$ at this label. With a single mobile
occupant, each end must have five contacts on the exchange side when
vacant, since four contacts would allow several alternatives. Write
$F$ for the five through the two ends and $X$ for the unchanged side.
The sixth vertex $z$ is on $X$ and sees at least four members of $F$.
These are the local facts required of a closed carrier.

Here is the graph obstruction, proved directly for the repository's
minimum counterexample in [Tight.no_third](Closed.lean).
Degree nine and primary optimality force each of $v,w$ to see a
four-clique on $X$.

* If $z$ sees all of $F$, both four-cliques contain $z$. By
  nonoverlap they coincide. Adjoining $v,w$ gives a six-clique
  meeting $F+z$ in exactly three vertices. Their union has nine
  vertices, violating [the eight-vertex bound](../bk9-core/Proof/LargeFive.lean).
* If $z$ misses only $u$ in $F$, then $u,z$ are nonadjacent tips
  joined to the four vertices of $F-u$. At least one exchange end
  belongs to this four. Its four-clique on $X$ contains $z$ and
  gives the [forbidden second five](../bk9-core/Proof/NoSecondFive.lean).

## Getting the actual swaps

For any member $w$ of the support of $x$, swapping $x,w$ gives a
filled primary minimum **if and only if** $X-x+w$ contains no five-clique.
[Complete.swap_iff](Direct.lean) uses the four-contact exchange on
$Y$ and the primary filling inequality on $X$. Membership in the
chosen family may impose additional restrictions.

For a free release we require this five-clique test and the fixed
restrictions for every private occupant. The count above supplies
$q\ge p+7-s\ge p+d-1$, exactly the [room inequality](SUPPORT.md).
All these exchanges preserve the score because the two vertices are
private to the same label, even if their individual indices differ.

At order eight a separate [missing-pair argument](FreeEight.lean) suffices.
There are four carrier members on each side. Two nonadjacent members
on $X$ are both nonprivate by universality. At most one occupant on
$Y$ is nonprivate. Thus $p\le2$ and $q\ge3$. For nonfree releases the
other cases in [Initial.lean](Initial.lean) are a triple divided one
against two and a paired index divided equally. All opposite members
of that index must pass the same tests.

## Exact boundary of the formalization

[Frame.separate](Initial.lean) starts with a minimum counterexample
and `Frame.Geometry`. It chooses the full minimizers, proves the supply
and the preservation of the score, and selects the holds by
[one maximum](SUPPORT.md#one-maximum). It assumes no lower bound on the pool at an ordinary free
release. The construction still has to provide the following data.

1. A nonempty family with fixed label assignments and the stated
   tests on prospective partners. For the exceptional cases, prove
   the missing-pair, triple or paired geometry.
2. For each ordinary release to be tested, produce `Rows.Routes`.
   This includes the covering and fixed-exception properties of
   [OpenRow](Flow.lean). For every receiving label provide either
   the small-carrier and exchange facts of `ClosedRow` or a path to
   an open private vacancy with a legal filling. Lean uses only the
   private-vertex restriction on intermediate steps.
3. After selection prove `Finish`, including the cross-state carrier
   facts and the trials and walks in a sink.

These are genuine hypotheses. In particular the graph obstruction
rules out the tight exchange once exhibited. It does not construct
the incidence labels or prove that every closed carrier is small.
[ThreeEdges.from_geometry](Construction.lean) gives the resulting
conditional theorem for every degree at least nine.
