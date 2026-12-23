# Count the vacancy twice

**Theorem.** Start with any filled primary minimum in the minimum
counterexample at nine. Fix the [carrier records and private rows](CARRIERS.md).
At a release of $x$ from $X$, let $Y$ be the other side, $Q=N(x)\cap Y$
and $D=D(Q)$. Say the release is clear if $x$ belongs to no recorded
four on $X$. Write $p,q$ for the numbers of private members of the row
$(X,D)$ on $X,Y$ respectively. These are the vertices passing the
reference test in [EightPlaces](EightPlaces.lean).

There is a nonempty family of full minima in which **every clear
release with $|D|\le6$ satisfies $q\ge p+1$**. All $q$ members on $Y$
are permitted exchange partners and every such exchange stays in
the family. No bare edge is needed. The choice of subdivision of a six
is arbitrary.

| Order | Possible $p$ at a clear release | Guaranteed partners |
|---|---:|---:|
| 5 | 1 | 2 |
| 6 | 1 | 2 |
| 6 | 2 | 3 |

See [supply_family](Supplied.lean), [small_supply and small_trials](SmallSupply.lean).
The labels have four occupants on $Y$, so $1\le p\le |D|-4$.
The result gives the [room inequality](SUPPORT.md) even with two
indices at a six. With the [large-carrier count](SevenOrMore.lean)
it covers all orders before holds are prescribed.

## Moving one vacancy

Delete $x$. This leaves a primary pair with one vacancy. A turn on
a blocked side puts the vacancy there and removes one occupant, at
equal cost, keeping that side five-clique-free. Require the removed
occupant to be permitted in every activated five.

Two facts about turns will be used.

* If insertion activates a unique five and costs at most four, any
  permitted departure from its four occupants works. At most one
  fails permission.
* Otherwise there is a turn with both ends tight. Each end, when
  vacant, has five contacts on the changing side and a four-clique
  of contacts on the unchanged side. This follows from the second
  release lemma for a unique five and the common departures for
  multiple fives. See [VacancyTurns](VacancyTurns.lean).

At a vacancy, **every activated four must be recorded**. If its
carrier were omitted, the two disjoint fours in the omission rule
would already use all eight places. Neither contains the vacancy.
The argument applies to the replacement carrier too, since it contains
the same five. By [the replacement lemma](../bk9-core/Proof/Partition/Labels.lean),
the entering vertex completes every extendible four touched by a turn.
Permission then makes the replacement carrier a subset of the old one.
A clique carrier stays unchanged. Hence a turn preserves the recorded
clique carriers and can only enlarge the collection of supersets of
records on each side. Call this collection the upper set.

For the moment maximize the upper set by cardinality among one-vacancy
states extending the initial records in this sense. All further turns
preserve the records exactly, by the antichain argument. We justify
using the original deletion as such a maximum below.

## The double count

Let $H$ consist of all vertices that can become the vacancy. For each
side separately, group the vertices of $H$ by the **set of recorded
carriers on that side containing them**. This set is their key.
A vacant vertex can fill a side exactly when its key there is empty.

A turn on a side exchanges two vertices with the same nonempty key
there. Indeed a carrier containing the entrant has its four occupants
on that side and must lose one of them. Conversely every recorded
four losing an occupant is completed by the entrant. Thus the number
of occupants of each group is constant along the walks. Each member
of a group with nonempty key can enter that side by a turn, so it
is universal in every carrier in the key.
See [VacancyClass](VacancyClass.lean).

Call a reachable vertex **shared** if both keys are nonempty. When
vacant it completes two disjoint fours. The resulting fives meet only
at that vertex, so it lies in no seven-clique. In any carrier $D$ in
either key, the universal vertices form a clique $U$ of size at most
six. Four of them occupy the side in question.

**A group consisting entirely of shared vertices has at least as
many occupants as members outside.** There are at most two outside,
by the bound on $U$. If there are fewer than three occupants, make
a member vacant. The first turn alternative would give at least
three occupants. In the second alternative both ends are tight.
A second member outside would be on the unchanged side and would
see all five vertices of the exchange five, contradicting
[Tight.no_third](Closed.lean). There is at least one occupant since
a turn exists. See [closed_count](VacancyBounds.lean).

Now suppose no filling is reachable. Every vertex of $H$ is shared.
Sum the preceding inequality over the groups on both sides. Each
placed vertex counts once inside and once outside. **The vacancy
counts twice outside.** This is impossible.

Thus the one-vacancy maximum extends to a full state without losing
records. The original deletion preserved the records of the full
maximum by clearance. A strict increase anywhere would therefore
improve that full maximum. This proves that the original deletion
itself was a one-vacancy maximum. It also proves that $x$ is universal
in its carrier, hence mobile. See [extend_gap](VacancyFill.lean) and
[mobile_of_clear](SmallSupply.lean).

## The fourth departure

Suppose a group has a shared member $w$ and $|U|=6$. Make $w$ vacant.
Its five $A$ on the other side meets $U$ in one or two vertices,
since four vertices of $U$ occupy the first side.

Every member $z\ne w$ of any five in $U$ is permitted there.
If the intersection has size two, the
[wing bound](../bk9-core/Proof/Partition/WingPermission.lean)
allows an outsider at most three contacts in $U$. If it has size
one, test permission on a five in $U$ containing both $z,w$.
The cliques $A$ and $U$ use all nine neighbours of $w$. An outsider
missing just $z$ in the test five would thus belong to $A$, giving
the [forbidden second five](../bk9-core/Proof/NoSecondFive.lean).
Permission transfers within the clique.

In particular, whenever a vacancy in this group can fill the other
side, all four occupants are reachable. Tight ends are impossible
because the other side is open. Even if $w$ is itself an occupant,
it is already reachable. See [SharedSix](SharedSix.lean).

## Choose the filling

Among full minima with the fixed records minimize

$$\sum_{\text{rows}}(p+1-q)_+.$$

Assume $q\le p$ at a clear release of order five or six. Delete it and
consider the groups above. This time count **only shared vertices**.
For each group with nonempty key write $i,o$ for its shared members
inside and outside its side at the deletion. For a group containing
a vacancy that can fill the other side, take a carrier in the key.
Use $p,q$ for the private counts in its row in the original full state.

$$i+q\ge3,\qquad o+p\le |U|-4.$$

Indeed every reachable occupant is shared or private to that row.
In the latter case filling the other side realizes its name.
Shared vertices outside and private vertices on the release side
use distinct places beyond the four occupants of $U$. This includes
the deleted vertex in its original private count.
See [VacancyRows](VacancyRows.lean) and [VacancyBalance](VacancyBalance.lean).

At the starting group $|U|\le6$ and $q\le p$, so $i>o$.
The initial vacancy is private, so every shared vertex counts once
on each side of the inequality. Some group has $o>i$. It admits an
opening by the closed-group bound. Its shared member gives $|U|\le6$.
If $|U|\le5$ then $o+p\le1$. If $|U|=6$ the fourth departure gives
$i+q\ge4$. Either way **$q\ge p+3$** at that row.

Fill there. A turn never changes the set of private members on their
release side, since their key there is empty. Only two summands change.
The first strictly decreases. The receiving row gains one outside
and loses one inside, leaving $q\ge p+1$ and its summand zero.
This contradicts minimality. ∎

## Scope

[ThreeEdges.from_supply](Supplied.lean) uses this argument directly.
The earlier `SmallRoutes` hypothesis is gone. The new score is uniform
across orders, so the family may differ from that of [the earlier
arrow argument](SUPPLY.md). The original stronger numerical target
$p+7-|D|$ would give three partners at order five. The result proved
here gives two there, sufficient for separation.

The shorter proof still needs a division giving the same-index
exchanges at simultaneous bare-edge releases through a recorded
own-side four (`Crossed`), and the sink data and walks after selection
(`Actions`). The [unconditional proof](../bk9-core/AllDegrees.lean)
is separate.
