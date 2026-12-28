# A candidate for the central lemma: critical graphs whose highs form cliques

**[Enough pairs, even for the nonlinear tests](PAIR_SLOTS.md).**
One test per low component can always be assigned distinct pairs of
positions for all its derivatives. Every subfamily of requests has at
least 6/5 as many available pairs. [Lean](../proofs/bk9-core/AgreementSlots.lean)
checks the counting and matching step from local bounds. This gives
a nonzero summand. A 30-vertex example defeats every local choice
of linear tests by cancellation. Quadratics repair that example.
Nonvanishing of the full sum remains open.

**[What would finish Conjecture 12.1?](AGREEMENT_SCORES.md)**
Stiebitz's component inequality limits the distinct representatives
argument to equality. A signed sum of pairwise color agreements gives
an exact extension score for every low component. The note gives a
polynomial formulation, the failure of the highest-degree shortcut
and the remaining global question. These are paper calculations.

**[Simultaneous repetitions by Brooks](DISTINCT_CLIQUES.md).**
Choose a mixed triple of high neighbors in each low component and
assign each triple a different high clique that it meets. Then all
the repetitions can be realized together, for any number of components.
[Lean](../proofs/bk9-core/AgreementMarriage.lean) gives a Hall
obstruction and confines all mixed pairs to two high cliques when
three components all offer triples. [Counting the remaining contacts](THREE_OFFERS.md)
rules out that case on paper. With two mixed triples in different
components, the [local pin lemma](../proofs/bk9-core/AgreementLocalPins.lean)
rules out [long cycles](../proofs/bk9-core/AgreementPinCover.lean)
as the third component. The [two-connected case](THREE_PINS.md)
and [end blocks](THREE_ENDS.md) force a leaf seeing a whole high
triangle on paper. The general deficient families remain open.

**[The fourth place and the third component](MIXED_LEAF.md).**
A least counterexample has at least three low components, and a low
with at least three high neighbors in at least two high cliques.
The argument works at every order. Putting a path end into a high
triangle lets the [triple selection](../proofs/bk9-core/AgreementCyclePacking.lean)
serve arbitrarily many cycles. With two low components, a mixed leaf
then forces [contacts at the other members of a high clique](../proofs/bk9-core/AgreementPeers.lean).
The deductions are written out on paper with the main exchange lemmas
checked in Lean. The case of three or more components remains open.

**[Conjecture 12.1, a contradiction proof with the open step marked](CONJECTURE_12_1.md).**
A low component blocks a coloring precisely when each color separately
passes a test on its contacts and whole blocks. This gives an
[irredundant cover on the highs](../proofs/bk9-core/AgreementTileCover.lean).
Excluding the cover remains open. A least counterexample must have
disconnected lows. If any low is isolated among them, there must be
at least three low components.
[Bridge argument](LOW_BRIDGES.md) ·
[Lean exclusion](../proofs/bk9-core/AgreementIsolated.lean)

**[A connected separator gives a smaller triple](CONNECTED_SEPARATOR.md).**
Suppose two exposed vertices always agree. If one connected set of
remaining degree at most four separates them, deleting part of that set
leaves three exposed vertices that agree. In a smallest region with
such a triple, we can erase the entire low-degree component of the
third vertex, keeping the other two terminals, and still join them.
[Lean descent](../proofs/bk9-core/AgreementDetour.lean) ·
[From a fan to the surviving path](../proofs/bk9-core/AgreementBypass.lean).
The path can pass through further high cliques.

**[Two separated components](TWO_BRANCHES.md).** For three exposed
vertices forced to agree, two of them high, the two-contact theorem
forces two separated components of original lows after setting aside
the terminals. Neither has an edge back to the deletion. In every
coloring their contacts can be chosen to give a tree on three parts.
[Lean proof for the three mates](../proofs/bk9-core/AgreementBranches.lean).
Each component need only reach two parts, and a contact can be at a
different high in the terminal's clique. This leaves a gap to the
single deletion theorem below. Conjecture 12.1 remains open.

**[Mixed matching theorem](MIXED_REPLACEMENT.md).** A single coloring
can now separate any matching of exposed high-low pairs avoiding
double contacts on high four-cliques, mixed with arbitrary pairs of
remaining degrees at most three. The key is that two repeated contacts
on a low triangle cannot cross if one is high. Without high four-cliques,
a high seeing three vertices of a connected low set must have a high
neighbor. [Lean](../proofs/bk9-core/AgreementReplace.lean) ·
[Application](../proofs/bk9-core/AgreementCenter.lean).

**[One more deletion](ONE_MORE_DELETION.md).** Suppose three vertices
of remaining degree at most four always agree in a four-colorable graph.
If two disjoint connected sets of vertices of degree at most four each
reach all three, avoid the three vertices themselves and have no edge
between the sets, one can delete a single neighbor and keep an agreement
with degrees at most three and four. Repeated contacts are allowed.
[Lean](../proofs/bk9-core/AgreementStep.lean) proves this without
criticality. In a least counterexample the three mates below therefore
[exclude such a pair of sets](../proofs/bk9-core/AgreementIntersection.lean).
For any two high mates,
[two separated induced paths of lows](EXTERIOR_PATHS.md) avoiding the
third mate must meet every further low path internally.

**[Three contacts land on a triangle](DIRECT_CONTACTS.md).** In a
least counterexample an outside vertex sees at most three vertices
of any connected set of lows. At three, the contacts themselves form
a triangle. With no high four-clique, three contacts from a high
[force the entire low component to be this triangle](../proofs/bk9-core/AgreementComponent.lean).
Deleting the resulting four-clique forces agreement
between two highs with exactly four neighbors left. Neither high
can reach the deleted clique again through lows. The note also
proves that after any nonempty deletion a single coloring can
separate an arbitrary matching on vertices of remaining degree at
most three. [Lean](../proofs/bk9-core/AgreementTrio.lean).
The general conjecture remains open.

**One vertex a color short.** [A degree-list theorem](ONE_SHORT.md)
allows a single vertex of degree at least three to have one fewer
color than its degree if deleting it leaves a connected triangle-free
graph. Thus every high has at most two neighbors in any connected
triangle-free set of lows. [Lean proof for all palettes](../proofs/bk9-core/AgreementParity.lean).

**A local test.** [Three common neighbors](EXPOSED_AGREEMENTS.md)
reduces the conjecture to finding two nonadjacent vertices whose common
neighborhood contains a three-vertex path. If both vertices are high,
any three common neighbors automatically form a triangle. In a least
counterexample two vertices with at most three neighbors each left
can be colored differently, regardless of their original degrees.
[Lean equivalence](../proofs/bk9-core/AgreementCriterion.lean).
The existence of the path is open.

**Persistent agreements.** [When an agreement forces an Ore separation](AGREEMENT_ORE.md)
gives an equivalent coloring test. Outside $K_5$, can we find two highs
that must agree in color after deleting two neighbors of one and one
neighbor of the other? [Lean checks the equivalence](../proofs/bk9-core/AgreementTest.lean).
In a least counterexample every agreeing pair of high contacts uses
just one edge each across the deletion. Adding the edge between them
forces a smaller non-Ore critical graph with a single extra edge
joining high cliques. [Lean proof](../proofs/bk9-core/AgreementBridge.lean).
The existence of a pair passing the test is open.

**Simultaneous exchanges.** [How agreements can vary together](PAIR_CLOSURE.md)
shows that after pairing the colors, one condition on two contacts
protects a whole low component. One parity condition on four contacts
can preserve two different solutions. In **every** vertex-critical
five-chromatic graph of maximum degree five, deleting a low component
with $b>0$ contacts leaves at least $2^{(h+b)/3}$ colorings on the $h$
highs. From each we can change between one and five highs and still
extend outside the deleted component. [Lean checks the graph theorems](../proofs/bk9-core/PairGraph.lean).
It remains to force an exchange which breaks the omitted obstruction.

**Colorings across a cut.** [What must a cut remember?](CUT_PALETTES.md)
compares all colorings on both shores. With five crossing edges in a
5-critical graph, one shore is always monochromatic on the cut or
two fixed positions can exchange roles. Both patterns occur in Ore
graphs. [Lean](../proofs/bk9-core/CutPalette.lean) checks the cut
theorem. The note also derives a fourteen-edge bound and its equality
case for the least-counterexample argument at degree nine.

**Repeated contacts.** [Counting repeated contacts on high triangles](TRIANGLE_PORTS.md)
gives two results at every order. If the low components are edges
meeting at most two high triangles each, [four colors suffice](../proofs/bk9-core/TriEdgeColor.lean)
with arbitrary repeated contacts. The proof allows different missing
colors on the triangles. A separate [mixed theorem](TRIANGLE_PORTS.md#a-mixed-three-color-theorem)
combines selected leaves of types $1+1+1$ and $2+1$ with certain
two-triangle components without leaves. It uses the four-critical
density theorem as an explicit hypothesis. The full triangle case
remains open.

**Cycles of agreements.** [Coloring through cycles of high triangles](TRIANGLE_RINGS.md)
proves four-colorability for 3-connected $K_5$-free graphs of maximum
degree five with high triangles, when each tiled low component meets
at most two triangles and each of its vertices meets each triangle
at most once. Cycles can overlap arbitrarily. The [Lean theorem](../proofs/bk9-core/TriTwo.lean)
uses no density input. The [three-triangle result](../proofs/bk9-core/TriPairs.lean)
requires two leaves in each tiled component and uses the published
four-critical density bound as an explicit hypothesis. The full
triangle case remains open.

**Shared contacts.** [What a blocked low component tells us](SIGNED_CONTACTS.md)
tracks a single color through the cut vertices. With three colors
on the highs, every tree piece without a perfect matching extends.
A [Brooks lemma](../proofs/bk9-core/TriSpacing.lean) permits a
high to serve several pieces. A [two-leaf lemma](../proofs/bk9-core/TriEnds.lean)
allows adjacent shared highs. A [forest of agreements](../proofs/bk9-core/TriClusters.lean)
can satisfy the remaining requests simultaneously. These are
sufficient conditions. The full triangle case is open.

**The third exit.** [Four departures force ten boundary edges](THIRD_EXIT.md)
proves that under single contact, the union of the exit components
pays at least ten even when all four departures (including the return)
land together. By forbidding moves only at triangles with uniformly
thin entries we force a **second distinct triangle** with four
departures. [Local theorem](../proofs/bk9-core/TriTen.lean) ·
[Global theorem](../proofs/bk9-core/TriSecond.lean).
The two claims may overlap and repeated contacts remain open.

**The ninth contact.** [Paying for the ninth contact](NINTH_CONTACT.md)
shows that every low blank can reach a wall or a triangle with
at least four departure edges, including the return. Under single
contact this forces a choice of three different new lows. Two
forbidden moves keep four contacts out of reach in the remaining
two-color pattern. [Lean checks both graph theorems](../proofs/bk9-core/TriEscape.lean).
The full triangle case remains open.

**High triangles.** [Moving a blank through a high triangle](TRIANGLE_SLIDES.md)
proves an all-orders case with common low neighbors and reduces
the coloring problem to triangles with at most one common neighbor.
[Lean checks the coloring and critical theorems](../proofs/bk9-core/TriCore.lean).
There is also an [exact obstruction to a slide](../proofs/bk9-core/TriBlank.lean)
and a [two-exit lemma](../proofs/bk9-core/TriFork.lean) under single
contact. The full triangle case remains open.

**The four-clique case is proved at every order, including edges among lows.**
[Moving a blank through the low vertices](LOW_SLIDES.md) shows that
when all high components are four-cliques with single contact,
the only 5-critical graph is $K_5$. In fact every $K_5$-free
graph in this class is four-colorable.
[Lean checks both graph theorems](../proofs/bk9-core/LowGraph.lean).
The proof counts the boundary of each reached low component and
compares the colors missing on entering a low four-clique from
opposite sides.

**The independent-low argument also gives a repair bound.**
[One extra blank](ONE_EXTRA_BLANK.md) gives a direct four-coloring
under the single-contact hypothesis. [Lean checks the graph theorem](../proofs/bk9-core/ClearGraph.lean).
Starting with one rainbow, [two blanks suffice](../proofs/bk9-core/ClearRepair.lean).
The stronger requirement of one blank throughout remains open.

**The general conjecture remains open.** Section 5 reduces it to 3-connected graphs. Section 6
settles cliques of order at most two in Lean. The searches in §13.1 reach
18 vertices and eight highs (argument and computation).

### Earlier work on the four-clique case

The coloring theorem above supersedes the finite lower bounds and
the sufficient conditions for existence in this case. The earlier
one-blank results use a stricter limit on intermediate colorings.

**Kempe exchanges.** [A support cannot transpose the vetoes of a wall](WALL_KEMPE.md).
At every order, a movable support has an exchange on one or three
vertices after choosing the initial clique permutations. On a
shortest route to such a row the first lost link leaves the same
veto, a common permutation and another common support.
[Lean](../proofs/bk9-core/KempePanel.lean) proves this alternative
to repair. [One clique](../research/blockers/kempe_fork.py) shows
the remaining difficulty.

**One rainbow.** [Where a veto chain must branch](VETO_BRANCH.md)
proves repair through **39 fully occupied four-cliques**. If a wall
row loses every support for a veto in one recoloring, two cliques
must exchange the colors they forbid. The edited row shares a port
with the wall row in exactly one of the two. Lean checks
[the branching lemma](../proofs/bk9-core/VetoBranch.lean),
[the swap](../proofs/bk9-core/VetoTurn.lean) and
[the count](../proofs/bk9-core/VetoCopy.lean).

[Following vetoes](VETO.md) also gives repair at every order if the
row–clique incidence graph has no cycle of length at most 36.
[The first-visit argument](RAINBOW.md) forces two disjoint wall
panels in a trap. We keep at most one rainbow and two exceptional
rows per switch. The general width-one repair problem remains open.

**Simultaneous blanks.** [How many branches must stay open?](WIDTH.md)
gives an [exact unrestricted test](../proofs/bk9-core/JointWidth.lean)
and an [ordering criterion](../proofs/bk9-core/Frontier.lean).
[One blank suffices](../proofs/bk9-core/BranchWidth.lean) in the
layered examples. On grids, restricting the number of disturbed
agreements can force unbounded width despite a one-blank detour.
Lean checks [the grid obstruction](../proofs/bk9-core/GridWidth.lean)
under local hypotheses. A random intermediate coloring gives an
upper bound $n/10+O(\sqrt{n\log n})$ when a solution exists.
The [local estimate](../proofs/bk9-core/Tenth.lean) is in Lean.
The concentration argument is on paper.

**One agreement for two.** [A local trade and its limits](REOPEN.md)
show that a double mark on an agreeing row buys two new agreements
unless a 4- or 6-cycle passes through that row in the remaining
incidence graph. At girth at least eight, local improvements reach
at least $(n-4)/4$ agreements. In general, settling even one of two
disagreements can require changing arbitrarily many previously agreed
values. Lean checks [the trade and count](../proofs/bk9-core/Trade.lean),
[the construction](../proofs/bk9-core/Layer.lean) and
[the fully occupied examples](../proofs/bk9-core/CloseLayer.lean).

**Persistent walks.** [An eight-row example and a two-row improvement
theorem](PERSISTENT.md) show why we may have to reopen an agreement.
A walk can survive all clique permutations and all attempted repairs
on differing rows alone. For $n$ lows, stability under two-row changes
forces at least $(n-4)/23$ agreements, or $(n-4)/7$ when the remaining
cliques share at most one row per pair. Lean checks [the example](../proofs/bk9-core/Persistent.lean),
[the exchange](../proofs/bk9-core/Pressure.lean) and
[the crossing and counting arguments](../proofs/bk9-core/Marks.lean).

**When a repair branches.** [The two shapes and a splice test](FORK.md)
show that a single blank can get stuck at a failed clique only if
all six rows on the other three ports agree. With a prescribed support
a minimal local repair changes at most three rows, independently.
In closest repairs every differing low lies on a directed walk between
the two requirements. Lean checks [the local geometry](../proofs/bk9-core/Fork.lean)
and [the global splice](../proofs/bk9-core/Splice.lean).

**One blank and lists.** [Landon's Brooks proofs and earlier sliding
arguments](BROOKS_ROUTES.md) put [the two blank proofs](BLANK.md)
in context. [A smallest repair is a path](CHASE.md) proves that every
inclusion-minimal completion of a one-blank degree-list coloring follows
a simple path. Lean checks [the path theorem](../proofs/bk9-core/Chase.lean),
[domination](../proofs/bk9-core/Dominate.lean) and
[the local form](../proofs/bk9-core/ChaseLists.lean).

[The six-contact theorem](SIX_DOORS.md) now allows one short list per
connected group of lows. This gives a [precoloring test](../research/blockers/precolor.py)
for seven and eight contacts, including some fully occupied families.
Lean checks [the return argument](../proofs/bk9-core/SixDoors.lean)
and [the theorem for local constraints](../proofs/bk9-core/SixRules.lean).
The graph reduction and precoloring applications are on paper.
The unrestricted case remains open.

**Saving a color.** [A simultaneous Brooks step](SPARE.md) gives a
forest test for independent lows and four-cliques at every order.
A two-clique exchange forces disjoint contacts outside a smallest
overload after removing isolated agreements. A separate greedy order
proves the case in which lows read fixed pairs in groups and each
clique serves at most two groups. This includes a family with
unbounded shortfall in the original two-bit test. Lean checks
[the choice theorem](../proofs/bk9-core/Spare.lean),
[the Brooks step](../proofs/bk9-core/SpareBrooks.lean),
[the four-clique test](../proofs/bk9-core/SpareFour.lean),
[the local exchanges](../proofs/bk9-core/SpareExchange.lean)
and [the grouped theorem](../proofs/bk9-core/SpareGroups.lean).
The general case is open.

**Repeated colors.** [The pair and rank arguments](PAIR_RANK.md)
rule out rank two for a maximum shortfall in a reduced counterexample.
At any rank, no violating set can pair its cliques so that each low
sees two complete pairs. A stronger test adds the option of forcing
equal colors by translating cliques while preserving both parities.
Lean checks [the pair calculations](../proofs/bk9-core/PairCover.lean),
[the pivot count and adaptive coloring](../proofs/bk9-core/PairRank.lean)
and [the translations](../proofs/bk9-core/ParityShift.lean).
The graph reductions and matrix arguments remain partly on paper.
[The repair script](../research/blockers/pair_rank.py) and
[the translation solver](../research/blockers/parity_shift.py)
check their output colorings. Unpaired witnesses of rank at least
three remain open.

**Two bits at every order.** [A binary rank criterion](TWO_BITS.md)
gives a sufficient condition for independent lows and four-cliques
of highs. A counterexample must contain a set of lows with
$2|X|\ge 3r(X)+b(X)+2$ even after removing duplicate lows and
groups of six or more lows seeing the same four cliques.
[Lean checks the representative theorem](../proofs/bk9-core/RankChoice.lean)
and [the coloring construction and finite estimates](../proofs/bk9-core/TwoBit.lean).
The matrix argument and the probabilistic extension are on paper.
[The constructive test](../research/blockers/two_bits.py) returns
a coloring or a rank obstruction. The latter can occur in colorable
graphs. The unrestricted case remains open.

**Reopening fourth-color choices.** [The exchange argument](TRIANGLE_REOPEN.md)
raises the minimum for independent lows and four-cliques of highs to
**56 cliques and 336 vertices**. Several earlier marks can be changed
at once. Minimizing the number of cliques with four allowed ports
lets us change even a fixed mark at the cost of enlarging the cover.
At equality we can drop both old ends and stay optimal, which
forces too many distinct neighbors outside the cover.
Lean checks [the Hall exchanges](../proofs/bk9-core/TripleReopen.lean)
and [the cover count](../proofs/bk9-core/TripleFixed.lean) on finite
data. The proof also uses graph arguments on paper, four-critical
density and earlier finite checks. The all-orders case remains open.

**Cumulative cost.** [Counting the fourth-color choices together](TRIANGLE_LEDGER.md)
gave the previous minimum of
**33 cliques and 198 vertices**. At a stop with Hall deficiency $D$,
previously chosen cliques must still have at least $6D$ contacts
in the obstruction. The proof also rules out equality in the
four-critical density estimate for triangle systems.
[Lean checks the charging lemmas](../proofs/bk9-core/TripleLedger.lean)
and [the Ore boundary calculation](../proofs/bk9-core/TripleFragments.lean).
The graph reductions and part of the counting are on paper. The
numerical bound uses the Kostochka–Yancey theorem and earlier finite checks.

**A fourth-color matching.** [Choosing the fourth color by Hall's theorem](TRIANGLE_MARRIAGE.md)
gives a sufficient condition at every order for independent lows and
four-cliques of highs. That argument gave the earlier minimum of
**18 cliques and 108 vertices**. [Lean](../proofs/bk9-core/TripleMarriage.lean)
checks the coloring theorem on port data. [The deficit lemmas](../proofs/bk9-core/TripleDeficit.lean)
check the tight-set argument and numerical implications. The bound
also uses paper arguments, four-critical density and the earlier
six-triangle computation.

**Three mixed rows.** [Three mixed rows marking two terminals](TRIANGLE_OWNERS.md)
proves repair at every finite order in the two-terminal case. A
second turn at a singly marked terminal sharpens the forest count.
In the root-only case one auxiliary selector models all other
guards. [Lean checks the count](../proofs/bk9-core/TripleOwners.lean)
and [replays the final plans](../proofs/bk9-core/TripleOwnerCases.lean).
The reduction uses a mathematical argument and a
[Python enumeration](../research/blockers/one_owner.py).

Together with [the group argument](TRIANGLE_GROUPS.md), this leaves
only the disconnected case with all three terminals marked among
systems with three mixed stationary rows.

**Two mixed rows, all finite orders.** [Turning the agreeing ends
together](TRIANGLE_TWO_ROWS.md) closes the case of two mixed stationary
rows marking exactly two terminals. A trap now requires at least
three mixed stationary rows. A sharper count leaves only the root,
and two failed single turns force a joint turn.
[Lean](../proofs/bk9-core/TripleTwoRows.lean) checks the local
restrictions, the count on normalized data and the final exchanges.
The reduction to those data remains a paper argument.

**Stationary third entries.** [How many turns must the stationary
rows forbid?](TRIANGLE_BOUNDARY.md) extends the forest argument.
Let $k$ count mixed stationary rows and $t$ the terminals among their
agreeing ends. A trap requires $t\le k$ and $k+t\ge4$ at every
order. Monochromatic stationary rows are unrestricted. The
[Lean checks](../proofs/bk9-core/TripleBoundary.lean) cover the local
tests, forest balance and equality arguments on normalized data.
The translation from actual exchanges remains a paper argument.

**Independent selectors, all finite orders.** [Returning along a
branch](TRIANGLE_RETURN.md) repairs a single rainbow row whenever
every retained row has an agreeing stationary pair and an independent
selector. A turn of the guard with its owner controls earlier contacts.
A forest count gives a choice of two turns when one is forbidden.
[Lean](../proofs/bk9-core/TripleReturn.lean) checks the local turns,
count, iteration on normalized forests and timing lemma. The translation
to and from the original triangle system remains a paper argument.

For the special case of independent lows and high cliques all of order four,
[choosing the fourth color first](PRIVATE_TRIPLES.md) excludes up to 12
such cliques and gives a density restriction at every order. Its packing
inequality is checked in Lean. [Three paths around a rainbow triple](TRIANGLE_EXCHANGES.md)
extends this to 14 cliques. The [matching argument](TRIANGLE_MARRIAGE.md) now supersedes
that size bound. The size bounds also depend on finite checks.
[Breaking one of the three paths](TRIANGLE_SWITCHES.md) gives a further
exchange test and a sharp result on swaps through five triangles.
[Alternating exchanges across a cut](TRIANGLE_CUTS.md) proves escape
at every order for systems recursively split by cuts of at most two good rows.

[Counting fixed ports](TRIANGLE_PINS.md) extends the three-swap check
through six triangles. In a trapped system on eight or more triangles,
some triangle must have every port change color relative to the defect
over the reachable colorings.

[Moving the third entries](TRIANGLE_FREEDOM.md) strengthens the count
using the number of reachable permutations at each triangle. It also
gives a cut theorem at every order when the third entries of the rows
can move independently of the agreeing pairs.

### Earlier bounds for independent selectors

The argument above supersedes these size bounds. The earlier
fixed-color tests also apply to abstract boards without the full
exchange structure.

[Removing saturated selectors](TRIANGLE_SATURATED.md) strengthens
the result when every retained row has a selector. Any trap in this
class needs at least 46 triangles, with four saturated selectors for
each of the three two-color sets. [Four demands and three choices of
path](TRIANGLE_CHANNELS.md) excludes the resulting path system at
every order when the one-color links come from the same guards.
This raises the bound to **48 triangles** in the independent selector
case (argument and local computation).

[One extra selector with three uses](TRIANGLE_SLACK.md) allows one
more selector with a single edge per port, even if a guard has a
split port. A trap in the independent selector case now needs at
least **94 retained rows and 49 triangles**. The proof uses a local
integer certificate. [Two single ports and a double](TRIANGLE_DOUBLE.md)
extends the argument to an extra selector with four uses and raises
the minimum to **95 retained rows**, still with 49 triangles.

[Growing a cut](TRIANGLE_GROWTH.md) replaces the local computations
in these selector bounds with a structural argument. It handles
$2,2,1$ and $2,2,2$ at every order. Each reduced board needs a full
background selector omitting its target. This raises the bound in
the independent selector case to **102 retained rows and 52 triangles**.
Lean checks the path case and the count under the stated hypotheses.
The reduction for disjoint edges is a paper proof.

[Two monochromatic selectors](TRIANGLE_MONO.md) excludes this pair
at every order by an argument and a finite local check. At 52 triangles
the extra palettes must be $\{0\},\{1,2\}$ up to renaming. The first
extra must block seven to ten demand paths on the two boards where
it survives.

[The mixed selector on board zero](TRIANGLE_MIXED.md) excludes that
last pattern at every finite order. Remove a split and its supporting
vertex, or count the twelve edge ends of the mixed selector. The
independent selector case now requires **105 retained rows and 54
triangles**. Lean checks the three-demand path lemma, local cut tables
and counting inequalities. The reductions and enumeration are external.

[Five charges per selector](TRIANGLE_FAMILY.md) extends the count
to arbitrary families. On one path board with $a$ demands, a trap
requires $3a\le\sum_i(r_i-1)$ over background labels with $r_i$
edges each, after removing empty-port labels. The proof uses no
enumeration. There are also split and three-board versions. The
general case with arbitrarily many extra selectors is open.

[Two singleton ports revisited](TRIANGLE_FOUR.md) gives a
structural bound of two units for a four-edge label on a board
with monochromatic background. The bound for six edges is three.
A trap with $N$ ordinary guards and $e$ monochromatic extras
therefore needs $N\le3e$. This rules out three full monochromatic
extras. The note also treats a four-use label alongside two full
extras for several palette patterns.

[Replaying a path](TRIANGLE_REPLAY.md) proves that a board with
at most two incidences per background label at each vertex needs
at least two full background labels to be trapped. This rules out
two full extras and a four-use selector of **any** palette. The
independent selector case now requires **107 retained rows and
55 triangles**. Lean checks the new cut argument on marked path
boards given the five-incidence lemma. That lemma and the reductions
are on paper. No enumeration is needed.

[Two stars force the same edge](TRIANGLE_FIVE.md) weakens the
two-incidence condition to the absence of a background label
meeting a vertex on all three ports. This excludes the remaining
five-use selector and raises the count to **108 retained rows**.
At 55 triangles all selectors must be full. Section 3 of the note
lists three remaining palette families.

[Two full labels on every board](TRIANGLE_STARS.md) rules out
all three families at once. A single full background label can
have stars anywhere. At a tip reached through another retired
label the star and a live guard would need five incidences.
Thus each target needs two full extras omitting it. Three full
extras would have to be monochromatic, one of each color.
Using the earlier monochromatic bound gives **111 retained rows
and 57 triangles** in the independent selector case. At equality
a further selector has three uses of two colors. The path argument
is checked in Lean given the five-contact lemma with no full
background live. The graph reductions and full bound are argued.

[A selector visible on one board](TRIANGLE_ISOLATED.md) excludes
this last pattern at every order. The two boards where the
selector disappears can pay twelve charges together. On the third, two full extras can pay four each
and the three-use selector at most three. This falls one short
of the required 24. A trap with independent selectors therefore
needs **112 retained rows and 58 triangles**. The proof uses
the earlier local projection tests. Lean checks the new local
cut arguments given their incidence data and the counting
deductions. Conjecture 12.1 remains open.

[What a fourth charge costs](TRIANGLE_FOURTH.md) treats the
four-use selector at every order. Two fourth charges would leave
six ends for the short selector's remaining obligations, which
take at least seven. This raises the independent-selector bound
to **113 retained rows**. At 58 triangles only 113 and 114 rows
remain. The note also repairs the continuing-edge cases in the
earlier proofs. The graph argument uses the projection tests.
Lean checks local implications and counts given their inputs.

[The two ends of the last singleton](TRIANGLE_FIFTH.md) rules
out the five-use selector at every order in the resulting model.
Every extra charge needs one end of the same edge. A double
charge at one end forces two free background contacts at the
other. This left **114 retained rows** as the only possibility
at 58 triangles. All 19 selectors are saturated. Four are full
extras, at most two of them mixed. Lean checks the local bounds
and numerical deductions from the stated data. The argument
also uses the extended projection tests.

[Change the fixed color at the neighbor](TRIANGLE_CASCADE.md) first
gave the five-edge pattern at each of twelve new vertices, raising
the bound to 127 triangles. [Returning along a branch](TRIANGLE_RETURN.md)
iterates the argument.

## 1. The class and the operation

Let 𝒞 be the class of 5-critical graphs of maximum degree 5 in which the vertices of degree 5 (the *highs*)
induce a disjoint union of cliques. The other vertices have degree 4 (the *lows*).

A *low split* replaces a low a by two non-adjacent new vertices x and y, each taking two of the four
neighbours of a, and adds a triangle of new lows adjacent to both x and y. It is the composition with K5 of
Ore and Hajós, so it preserves 5-criticality, and it preserves 9·|V| − 4·|E|. The result is again in 𝒞 when
each of x, y takes only lows, or both ends of a 2-clique of highs.

Known members: K5 (no highs); O5 (two highs), which is the low split of K5; C5[K2] minus a vertex, called X
below, and the graph Γ of §47(d) (four highs each, forming a 4-clique).

The [classification of the Ore members](SEVEN_STATIC_GRAPHS.md) gives
eight isomorphism types, all of order at most 17. It uses the
[low-split argument](STATIC_SHORT.md#lemma-g-in-three-paragraphs)
on the graph alone.

## 2. The conjecture

> **Conjecture.** Let M be in 𝒞. If no vertex outside a 4-clique of highs has two neighbours in that clique,
> then M is 5-Ore.

Equivalently: every graph in 𝒞 that is not 5-Ore has a 4-clique of highs and a vertex outside it with two
neighbours in it. X and Γ are the smallest such graphs.

Known cases: independent highs (Kostochka, Rabern and Stiebitz, Theorem 1.8: a critical graph with χ = Δ = 5
and independent highs is O5); highs forming one clique (§47(d), `CLIQUE_HIGHS.md`).

This is Lemma F of `BOOK_SKELETON.md` **without the hypothesis that a low sees at most two highs**, and with
the groups taken to be the cliques of highs. That hypothesis is the main output of the exchange system
(Lemma D, manuscript VIII §§2–4).

**A wrong version, recorded.** A first formulation said that every graph in 𝒞 arises from K5, X or Γ by low
splits. The search refuted it at 14 vertices: composing Γ with K5 along an edge between two lows (delete the
edge, attach a 4-clique of new lows, two to each end) gives a graph in 𝒞 with no pair of non-adjacent highs
sharing a low triangle. The non-Ore graphs in 𝒞 found so far are X, Γ and their Ore compositions with K5,
in either role.

## 3. Evidence (computed)

`research/blockers/high_cliques.py`, run on the cloud workspace with python-sat. For n vertices and a list
of clique sizes for the highs, the search is a SAT instance with exact degrees and every edge critical;
4-colourable candidates are cut off lazily; it stops when the instance is unsatisfiable, so each line is
exhaustive. A graph that is not 5-Ore has 9n − 4e ≤ 2, that is n ≤ 2h + 2 for h highs.

| Highs h | Clique sizes | Orders searched | Graphs found |
|---|---|---|---|
| 2 | (1,1) | 9 (control) | O5 |
| 4 | all 5 partitions with parts ≤ 4 | 7 to 10 (all orders with n ≤ 2h + 2) | X at n = 9 and Γ at n = 10, both with sizes (4) |
| 6 | all 9 partitions | 9 to 13 | two graphs at n = 13 with sizes (4,1,1): the two low splits of X at its vertex without high neighbours |
| 6 | all 9 partitions | 14 (the last order with n ≤ 2h + 2) | three graphs with sizes (4,1,1): Ore compositions of Γ with K5 (one along an edge, two low splits); sizes (3,3): none (5,950 candidates, 166 s); the other seven partitions: none |
| 8 | all 15 partitions | 10 to 13 (orders up to 18 are possible) | none |

**Proposition (computed, with Kostochka–Yancey quoted).** The conjecture holds for graphs with at most six
highs. The graphs in 𝒞 with at most six highs that are not 5-Ore are exactly seven: X (9 vertices), Γ (10),
two on 13 vertices and three on 14 vertices, the last five being Ore compositions of X or Γ with K5.
(The number of highs is even. With no high the graph is K5 by Brooks. With two highs: §47(d) for adjacent
highs, Kostochka–Rabern–Stiebitz for non-adjacent ones. With four and six highs: the table, which covers every
order allowed by n ≤ 2h + 2.)

In every graph found that is not 5-Ore, a vertex outside the 4-clique of highs has two neighbours in it. No
graph was found that satisfies that condition and has a low with three high neighbours. So within these
orders the hypothesis "a low sees at most two highs" is never what excludes a graph. The Lean theorem
`BK9.V3.Static.impossible` is consistent with every line, as it must be.

## 4. What it would change in the proof

Lines 7 and 8 of the skeleton would read:

7′. The highs of the witness M induce disjoint cliques: adjacent highs have the same four opposite neighbours.
8′. A 4-clique of highs together with its four opposite neighbours is an 8-clique of G, and no outside vertex
    sees two vertices of an 8-clique (Lemma A). So by the conjecture M is 5-Ore.

Lemma F (7,810 lines of Lean) would be replaced by the conjecture, and the bound "a low sees at most two
outside highs" in Lemma D would no longer be needed for line 8. For line 9 the graph conclusion of Lemma G
only needs every induced four-cycle of highs to meet a K₄. This holds automatically for disjoint
cliques of highs. The protected labels still need to be handled for the original partition witness.

## 5. Reduction to 3-connected graphs (argued, 22 December 2026, 19:40 PST)

Write p(M) = 9|V| − 4|E|. In a graph with all degrees 4 or 5 this is (number of lows) − (number of highs).
Quoted: for a 5-critical graph p = 5 if it is 5-Ore and p ≤ 2 otherwise (Kostochka–Yancey; in Lean,
`density_bound`). The *4-clique condition* is the hypothesis of the conjecture.

> **Reduction Theorem.** Let M be in 𝒞 and let {x, y} separate M. Then
> 1. x and y are non-adjacent highs, and M is the Ore composition of two 5-critical graphs G1 and G2 with
>    fewer vertices, in which x and y (in G1) and the merged vertex z (in G2) are lows;
> 2. G1 and G2 are in 𝒞, and p(M) = p(G1) + p(G2) − 5;
> 3. if M satisfies the 4-clique condition, so do G1 and G2.
>
> Hence **the conjecture is equivalent to: K5 is the only 3-connected graph in 𝒞 that satisfies the
> 4-clique condition.** Without that condition: every graph of 𝒞 is built by Ore compositions from
> 3-connected graphs of 𝒞.

*Proof.* 1. Classical (Dirac, Gallai): a 5-critical graph with a separating pair {x, y} has xy not an edge and
is the union of two graphs G1′, G2′ meeting in {x, y}, such that G1 = G1′ + xy and G2 = G2′ with x and y
identified to z are 5-critical. Degrees in a 5-critical graph are at least 4. So x and y have at least 3
neighbours each in G1′, hence at most 2 each in G2′ (maximum degree 5). The degree of z is at most the sum of
those two numbers and at least 4, so both are 2, the two neighbourhoods are disjoint, and x, y have degree 5 in
M, degree 4 in G1; z has degree 4 in G2. All other vertices keep their degrees.
2. The highs of G1 and of G2 are highs of M other than x, y, with the same adjacencies among them (the new edge
xy and the vertex z are not highs), so they induce disjoint cliques. Counting: |M| = |G1| + |G2| − 1 and
‖M‖ = ‖G1‖ + ‖G2‖ − 1.
3. A 4-clique Q of highs of G1 or G2 is a component of M[highs] avoiding x and y. In G1 the neighbourhoods in Q
of outside vertices are as in M. In G2 the only new outside vertex is z, and z has no neighbour in Q: a high
of M adjacent to a vertex of Q lies in Q, and x, y do not.
For the equivalence: take a counterexample M with fewest vertices. If M had a separating pair, then by 2 one of
G1, G2 would have p ≤ 2 (otherwise p(M) = 5), and by 2 and 3 it would be a smaller counterexample. So M is
3-connected, and M ≠ K5. Conversely a 5-Ore graph other than K5 has a separating pair by construction, so a
3-connected graph of 𝒞 other than K5 is not 5-Ore. ∎

**Check (computed).** Among the graphs found by the search: X and Γ are 3-connected; each of the five graphs
with six highs has exactly one separating pair, two non-adjacent highs with 2 + 2 edges into one side and
3 + 3 into the other; the graphs with eight highs on 14 and 15 vertices (below) are 3-connected.

## 6. The case of small cliques (proved in Lean, 22 December 2026, 20:55 PST)

**In Lean.** `proofs/bk9-core/SmallCliques.lean` (1,339 lines, Mathlib only) and `SmallCliquesOre.lean`:

    theorem BK9.SmallCliques.four_colourable (S : Finset V)
        (hdeg : ∀ v ∈ S, #{nbrs of v in S} = 4 ∨ #{nbrs of v in S} = 5)
        (hhigh : every vertex of S with 5 neighbours in S has at most one such neighbour)
        (hK5 : S contains no five mutually adjacent vertices)
        (hp : #lows ≤ #highs + 2) :
        ∃ c : V → ℕ, (∀ v ∈ S, c v < 4) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

    theorem BK9.V3.CriticalOn.ore_of_small_high_cliques (h : CriticalOn G S)
        (cap : ∀ v ∈ S, degIn G S v ≤ 5)
        (small : ∀ x ∈ S, degIn G S x = 5 → #{y ∈ S | G.Adj x y ∧ degIn G S y = 5} ≤ 1) :
        FiveOreOn G S

(Hypotheses of the first are paraphrased; the exact text is in the file.) The first uses no criticality: it
is a statement about any graph with these degrees. The second joins it to the density theorem of the package
(`CriticalOn.non_ore_bound`). Checked: Konigsberg run 51247847023 (the first file alone, first attempt) and
run 51250010134 on bkdb `ad83561` (whole package, 19,680 jobs; both theorems depend only on `propext`,
`Classical.choice`, `Quot.sound`). The Lean proof follows the argument below, with one change of
organisation: the three colourings of the triangle case are instances of one lemma (`general_recipe`: lows
in a set A get colour 1, lows in B colour 2, the rest 3; "special" highs get 2, the others 0 or 1 with 0 on a
prescribed independent set), and "the lows are a triangle plus at most one edge" is proved by counting
ordered adjacent pairs (`classification`).

> **Small-Cliques Theorem.** Let M be a 5-critical graph of maximum degree 5 in which every component of the graph induced
> by the highs has at most two vertices. Then M is 5-Ore.

This contains the theorem of Kostochka, Rabern and Stiebitz for independent highs (given Kostochka–Yancey) and
needs no condition on 4-cliques.

*Proof.* Suppose M is not 5-Ore, so p ≤ 2. Let m1 be the number of isolated highs. An isolated high has 5 low
neighbours and a high with a high neighbour has 4, so counting the edges between lows and highs gives
2·e(L) = 4·|L| − 5·m1 − 4·(|H| − m1) = 4p − m1 ≤ 8, where e(L) is the number of edges between lows.
So there are at most 4 edges between lows.

(1) If the lows induce a bipartite graph, colour the highs with colours 1, 2 (they induce a matching and
isolated vertices) and the lows with 3, 4. So the lows contain an odd cycle, which with at most 4 edges is a
triangle uvw, and at most one further edge f joins two lows.

(2) If f meets the triangle, say f = ua, then u has exactly one high neighbour x. Colour the highs with 1, 2 so
that x gets 1; put u ↦ 2, v ↦ 3, w ↦ 4 and every other low ↦ 3 (a is adjacent to no low but u).

(3) Otherwise each of u, v, w has exactly two high neighbours, and every low outside the triangle has no low
neighbour except possibly through f = ab.
(3a) If some triangle vertex, say u, has two non-adjacent high neighbours, they lie in different components of
the highs: colour the highs with 1, 2 so that both get 1, and put u ↦ 2, v ↦ 3, w ↦ 4, a ↦ 3, b ↦ 4, every
other low ↦ 3.
(3b) Otherwise the two high neighbours of each triangle vertex are adjacent: pairs K_u, K_v, K_w. They are not
all the same pair, or the triangle with that pair would be a K5. Say K_w ≠ K_u = {x, x′}. Colour x ↦ 1,
x′ ↦ 3 and all other highs with 1, 2. Then u can take 2; w can take 3 or 4; v can take 4 if K_v = K_u and 3
otherwise; so the triangle is coloured with u ↦ 2. Every low without low neighbours sees only colours 1, 2, 3
and takes 4. For f = ab: both can take 4, so it suffices that one of them can take another colour. If a is not
adjacent to x′, a ↦ 3 and b ↦ 4; the same with b. If both are adjacent to x′, exchange the roles of x and x′.
If both are adjacent to x and to x′, each has one further high neighbour, outside K_u; colour so that the one
of a gets 1; then a ↦ 2, b ↦ 4.
In every case M is 4-colourable, a contradiction. ∎

**Check (computed).** The search finds no graph that is not 5-Ore for any list of clique sizes with all parts
at most 2, for 4, 6 and 8 highs in the orders listed in section 3 and below.

## 7. A tool from Kierstead and Rabern (argued; proof included, so nothing rests on the citation)

> **Kernel Lemma.** Let M be 5-critical, A an independent set, B a set of vertices disjoint from A. Then the number
> of edges between A and B is at most Σ over A ∪ B of (d(v) − 3), minus 1.

For M in 𝒞: (edges between A and B) ≤ (lows in A ∪ B) + 2·(highs in A ∪ B) − 1.

*Proof.* Suppose not and take A, B violating it with A ∪ B smallest; let F be the subgraph induced by A ∪ B.
Orient the edges between A and B so that every vertex v gets at least d(v) − 3 of them pointing into it: such an
orientation exists, because if a set S had fewer than Σ_S (d(v) − 3) such edges touching it, then
A − S, B − S would be a smaller violating pair. Keep the edges inside B in both directions. Every induced
subdigraph has a kernel: if every B-vertex in it has an arc to an A-vertex in it, take its A-vertices;
otherwise take a B-vertex b with no such arc, delete b and its neighbours, and recurse. So by the kernel lemma
(Bondy–Boppana–Siegel) F can be coloured from any lists of sizes out-degree + 1, and out-degree + 1 is at most
d_F(v) + 4 − d(v), the number of colours left at v by a 4-colouring of M − F. So M is 4-colourable. ∎

**Corollary.** In a graph of 𝒞 with m_s high cliques of size s: |L| ≥ 3·m1 + 2·m2 + m3 + 1 (take one high from
each clique and all lows). If the graph is not 5-Ore this gives m1 ≤ m3 + 2·m4: isolated highs are outnumbered
by large cliques. The Kernel Lemma is weak when the highs lie in 4-cliques; there the Hall–König argument of
`BK9_SKELETON.md` §4 is the tool.

## 8. A colouring lemma from Shannon's theorem (argued)

The proof of the case without slack (`BK9_SKELETON.md` §4) colours the highs by König's theorem and makes every
cycle of lows *see three different colours*. That cannot help a low component that is a tree: an isolated low is
stuck exactly when its four high neighbours have four different colours. A tree needs a *repeated* colour.

> **Shannon Lemma.** Let M be a graph whose vertices are highs and lows, the highs inducing disjoint cliques with at
> most 4 vertices and every low having degree at most 4. Suppose every component T of the lows is given two
> highs x_T, y_T, lying in different cliques and adjacent to a common vertex a_T of T, such that all the chosen
> highs are distinct and at most three are chosen in each clique. Then M is 4-colourable.

*Proof.* Form the multigraph Γ whose vertices are the cliques, with one edge for each T joining the cliques of
x_T and y_T. It has no loops and maximum degree at most 3, so by Shannon's theorem (a multigraph of maximum
degree Δ has a proper edge colouring with ⌊3Δ/2⌋ colours) it has a proper 4-edge-colouring. Give x_T and y_T the
colour of the edge T, and give the remaining highs of each clique the colours not yet used in it. The highs are
properly coloured. Colour each component T in order of decreasing distance from a_T: a vertex other than a_T
still has an uncoloured neighbour when its turn comes, so at most 3 colours are excluded; a_T has two
neighbours of the same colour, so again at most 3 are excluded. ∎

So **in a 5-critical graph of 𝒞 no such choice exists**: the low components cannot all be served by disjoint
pairs. A component that is an odd cycle or a clique on 3 or 4 vertices can instead be given three highs to be
coloured differently (as in the König argument: such a component is stuck only if it sees at most two colours);
it becomes a vertex of Γ of degree 3, and with at most three highs used per clique Shannon's theorem still
applies, bipartite or not. What the Shannon Lemma cannot do is use the fourth
vertex of a 4-clique of highs: then Γ has degree 4 and needs König, hence a bipartite Γ. That is exactly where
the conjecture is open: many low components per 4-clique.

## 9. Evidence for eight highs (computed, 22 December 2026)

Search as in section 3, now with two sound accelerations (ordering the highs inside each clique by their
adjacency to the lows; cutting each colourable candidate with several colourings), checked against the known
lists. A graph that is not 5-Ore has at most 18 vertices.

| Vertices | Result |
|---|---|
| 10 to 13 | all 15 lists of clique sizes: none (section 3) |
| 14 | three graphs with two 4-cliques of highs (p = −2), all violating the 4-clique condition; every other list: none |
| 15 | four graphs with two 4-cliques (p = −1), all violating the condition; sizes (4,3,1): none with the condition (without it the run did not finish); every other list: none |
| 16 | every list with a 4-clique, the condition imposed: none. Sizes (3,3,2): none (979 candidates, 210 s). Sizes (3,3,1,1) and (3,2,2,1): none (also excluded by the corollary of the Kernel Lemma). The remaining lists: none |
| 17 | with the condition: (4,4), (4,2,2), (4,2,1,1): none. **Not finished:** (4,3,1), (3,3,2). **Not run:** (3,3,1,1), (3,2,2,1) |
| 18 | **Not finished:** (4,4). **Not run:** the others |

So **the conjecture holds for graphs with eight highs on at most 16 vertices**, and a counterexample with eight
highs would have 17 or 18 vertices and clique sizes (4,3,1), (3,3,2), (3,3,1,1), (3,2,2,1) or, on 18 vertices
only, (4,4), (4,2,2), (4,2,1,1). Lists with all parts at most 2 are settled at every order by the Small-Cliques
Theorem, and (4,1,1,1,1), (3,2,1,1,1), (3,1,1,1,1,1) by the corollary of the Kernel Lemma (both argued).
Every run ended either with the instance unsatisfiable or at its time limit, as marked.

**3-connected graphs of 𝒞 found so far:** K5; X (9 vertices, p = 1); Γ (10, p = 2); three graphs on 14 vertices
(p = −2) and four on 15 (p = −1), each with two 4-cliques of highs. All but K5 violate the 4-clique condition.

## 10. What is missing

1. **A proof.** By the Reduction Theorem it is enough to show that K5 is the only 3-connected graph of 𝒞 with the 4-clique
   condition. By the Small-Cliques Theorem a counterexample has a clique of at least three highs.
2. **A plan, not carried out.** The Kernel Lemma is an expansion inequality (a set of independent highs has many low
   neighbours); the Shannon Lemma and the König argument turn a system of distinct representatives into a colouring. A
   proof along these lines would derive a Hall-type condition from the Kernel Lemma and feed it to the Shannon Lemma. The step
   that is missing is the Hall-type condition when a 4-clique of highs meets many tree components of lows.
3. **The conjecture may fail at large orders.** With m cliques of highs and of the order of m low components,
   a random colouring of the cliques leaves each component stuck with probability between 3% and 10%, and
   each component shares a clique with a few dozen others. That is outside the range of the local lemma, so
   the usual probabilistic argument does not show that such graphs are 4-colourable, and the exhaustive
   search stops at 16 to 18 vertices. Nothing in the Lean proof of the degree-9 theorem depends on the
   conjecture: there the hypothesis "a low sees at most two outside highs" is proved.
4. Line 7′ for all highs. In the Lean proof some highs ("inactive", on protected labels) are first removed
   by a reduction; whether line 7′ holds before that reduction has not been checked.
5. Lean. The Small-Cliques Theorem is formalised (section 6). The Reduction Theorem, the Kernel Lemma and
   the Shannon Lemma are argued, not formalised.

## 11. Overlap with Wang's preprint (noted 22 December 2026, 21:30 PST)

Wang's preprint [arXiv:2612.33470v1](https://arxiv.org/abs/2612.33470v1) (20 December 2026) contains
several statements of this note, with earlier date.

| Here | In the preprint | Remark |
|---|---|---|
| §5, Reduction Theorem | Lemma 3.10 | His holds for every 5-critical graph of maximum degree 5; ours assumed clustered highs |
| §6, small cliques | Lemma 6.1 | Same statement; his proof is three paragraphs; ours is in Lean |
| §7, kernel inequality | Lemma 8.1 | Same lemma, both after Kierstead and Rabern |
| the eight clustered Ore graphs | Lemma 6.3 | Same list: K5 and his forms 1, 2a, 2b, 3, 4a, 4b, 5 |

His Lemma 6.2 combines the first two: a non-Ore graph of the class has a high clique with at least three
highs that are not endpoints of a detachable four-clique. He does not claim the conjecture of §2 and does
not need it. The conjecture stays open.

## 12. What the conjecture would remove from the proof (argued, one reading, 22 December 2026, 23:00 PST)

In Wang's setting every witness satisfies the hypotheses of the conjecture of §2.

* The highs of a witness induce disjoint cliques of order at most four (his Theorem 5.5).
* The 4-clique condition holds. Let P be four highs forming a clique. They are a group with common support Q,
  and by his Lemma 7.5 the support class D has order 8, with D ∩ Y = Q, so D meets the witness's side in
  exactly P, and every member of P is universal in D. A vertex z of the side outside P is therefore outside D.
  If D is an eight-clique, z has at most one neighbour in it (his Lemma 2.4). Otherwise D is a core with
  independent tips, P lies in the core, and z has at most 9 − 8 = 1 neighbour in D (his Lemma 2.8).

So if the conjecture holds, every witness is 5-Ore, and the proof ends with the exclusion of Ore witnesses
(his Theorem 7.7, or the first-return cut of `proofs/book`). All of his §8 (the kernel inequality, domains and
spares, the charging argument, the final colouring) and pages 4 to 6 of the seven-page note would not be needed.

This is the strongest reason to settle the conjecture. It is a statement about 5-critical graphs alone, with
no partition in it. Status as before: true for at most six highs and for eight highs on at most 16 vertices
(§3, §9); the cases of cliques of one or two highs are proved (§6, in Lean); open in general, and it may fail
at large orders. If it fails in general, a weaker form that adds what a witness also satisfies (a releasable
low sees exactly one whole high clique; fixed lows use all their edges) may still hold and would serve as well.

## 13. First attack on cliques of three and four (22 December 2026, 23:20 PST): not proved

**13.1 Every counterexample has at least 17 vertices and at least 8 highs (computed and argued).**
Write h, l for the numbers of highs and lows and m_s for the number of high cliques of order s. A graph of the
class that is not 5-Ore has l ≤ h + 2. Counting edges between highs and lows gives
5 m1 + 8 m2 + 9 m3 + 8 m4 ≤ 4 l, and a low sees at most one member of each 4-clique of highs. The number h is
even. For h ≤ 6 the searches of §3 are complete, since then n ≤ 2h + 2 ≤ 14. For h = 8 they are complete for
n ≤ 16 (§9); n ≤ 13 is impossible by the count. For h = 10 and n ≤ 16 the count leaves only cliques (4,4,2) on
16 vertices with every low seeing four highs, which is impossible: each low would see both highs of the pair,
giving those highs six low neighbours. For h ≥ 12, n ≥ 18. So the conjecture holds for every graph on at most
16 vertices.

On 17 vertices the cases left are h = 8 with cliques (4,3,1), (3,3,2), (3,3,1,1), (3,2,2,1), and h = 10 with
(4,4,2), (4,3,3), (4,4,1,1); the other lists are excluded by the count, by the bound l ≥ 3 m1 + 2 m2 + m3 + 1
of §7, by the small-cliques theorem, or were exhausted before. These seven, and the thirteen cases on 18
vertices, are running on GitHub runners (Konigsberg workflow "high cliques search") with
`research/blockers/high_cliques2.py`.

First results (run 51274714352, 23:25 PST): exhausted with no graph are all three cases with ten highs on 17
vertices, namely (4,4,2), (4,3,3), (4,4,1,1), and on 18 vertices (4,4), (4,4,2), (4,3,3), (4,4,1,1), (4,3,2,1),
(4,2,2,2). So on 17 vertices only eight highs remain: (4,3,1), (3,3,2), (3,3,1,1), (3,2,2,1). Those four and
seven cases on 18 vertices were still running.

**Final results of that run (read 23 December 2026, 05:15 PST).** All twenty jobs ended; in each the control
step reproduced the one known graph for (2,2) on 13 vertices. No job found a graph.

| Vertices | Cliques of highs | Outcome | Candidates tested | Seconds |
|---|---|---|---|---|
| 17 | (4,3,1) | exhausted | 613 | 462 |
| 17 | (3,3,2) | exhausted | 3177 | 10431 |
| 17 | (3,3,1,1) | exhausted | 925 | 3200 |
| 17 | (3,2,2,1) | exhausted | 322 | 486 |
| 17 | (4,4,2), (4,3,3), (4,4,1,1) | exhausted | 0 | 0 |
| 18 | (4,2,2) | exhausted | 1329 | 5896 |
| 18 | (4,2,1,1) | exhausted | 472 | 2511 |
| 18 | (3,2,2,1) | exhausted | 1924 | 10992 |
| 18 | (3,3,3,1) | exhausted | 31 | 266 |
| 18 | (4,3,3) | exhausted | 584 | 75 |
| 18 | (4,4), (4,4,2), (4,4,1,1), (4,3,2,1), (4,2,2,2) | exhausted | 0 to 142 | under 20 |
| 18 | (4,3,1) | **time limit**, not exhausted | 1429 | 19701 |
| 18 | (3,3,2) | **time limit**, not exhausted | 4999 | 19564 |
| 18 | (3,3,1,1) | **time limit**, not exhausted | 2404 | 19503 |

So all seven cases on 17 vertices are exhausted: **every counterexample has at least 18 vertices** (claim
`high-cliques-at-most-17-vertices`). On 18 vertices ten of the thirteen cases are exhausted and three remain,
all with eight highs and ten lows: (4,3,1), (3,3,2), (3,3,1,1). A job on a GitHub runner cannot run longer
than six hours, so these three need the search split into parts or a faster model.

What this rests on. The search is one SAT model (`high_cliques2.py`), run once per case; it was not repeated
with the first model. It assumes a counterexample of least order, and uses three facts about one: the lows
induce a Gallai forest (Gallai), some low has three high neighbours (Lemma F), and no two non-adjacent highs
are both joined to a triangle of lows (§5, argued). The case list for 17 vertices is the count above (argued).

**Splitting the search (23 December 2026, 06:35 PST).** `research/blockers/high_cliques_split.py` fixes the
adjacencies between the first lows and the highs, in a fixed order, and searches each assignment ("part")
separately. Parts that the model without the criticality clauses already refutes are dropped; the rest are
searched with the full model, each with a hard time cap; the script then checks that the finished parts cover
everything. Controls through this path: the one known graph for (2,2) and the two for (2,1,1) on 13 vertices
are found.

Cliques **(4,3,1) on 18 vertices: exhausted, no graph** (Konigsberg workflow "high cliques search (split)",
run 51353285302, bkdb commit `29256a0`): 24 variables fixed, 508 parts, every one exhausted, 90,056 candidates
tested, 10,715 seconds of computing in all, the longest part 356 seconds. As one job the same case had not
finished in 19,700 seconds. So on 18 vertices two cases remain, (3,3,2) and (3,3,1,1); both are running in
the same workflow, split on 16 variables.

First round for those two (same run, read 23 December 2026, 09:35 PST), 16 variables fixed, no graph found:

| Cliques | Parts | Exhausted | Stopped at the time cap | Computing |
|---|---|---|---|---|
| (3,3,2) | 307 | 278 | 29 (cap 2,600 s) | 283,288 s |
| (3,3,1,1) | 485 | 480 | 5 (cap 1,650 s) | 139,728 s |

The 34 unfinished parts are listed in `research/blockers/roots/n18_332.roots` and `n18_3311.roots`. A second
round splits each on 8 more variables (581 and 80 parts) in the same workflow. Neither case is settled until
every part of the second round is exhausted.

**Second round (Konigsberg run 51395635984, bkdb commit `41e5db4`, read 23 December 2026, 11:40 PST): every
part exhausted, no graph.**

| Cliques | Second-round parts | Exhausted | Longest part | Computing, both rounds |
|---|---|---|---|---|
| (3,3,2) | 581 | 581 | 978 s | 377,342 s; 564,034 candidates in the exhausted parts |
| (3,3,1,1) | 80 | 80 | 412 s | 148,068 s; 215,788 candidates |

`high_cliques_split.py check` confirms for each case that the roots file is exactly the set of parts round
one left, and that every live part below those roots is exhausted.

So all thirteen cases on 18 vertices are exhausted: **the conjecture holds for every graph on at most 18
vertices** (claim `high-cliques-at-most-18-vertices`). A graph that is not 5-Ore with h highs has at most
2h + 2 vertices, so this also settles every graph with at most eight highs: **a counterexample has at least
19 vertices and at least ten highs.** With ten highs it has at most 22 vertices.

This is argued and computed, not Lean: one SAT model, each case run once (three of them split into parts), and
the lists of cases per order come from the counts above. The conjecture itself is open.

**13.2 Fours only: a reformulation (argued).** Suppose every high lies in a 4-clique of highs. Each high has
exactly two low neighbours. Let C be the multigraph on the lows with one edge per high, joining its two low
neighbours; each 4-clique is then a set of four pairwise disjoint edges of C, and C together with the low graph
L is 4-regular. A colouring of the highs is a map ψ from the edges of C to four colours, injective on each
4-clique. It extends to the lows unless some component of L is bad for the lists it leaves. For a tree
component T the degree-list theorem makes this exact: T is bad if and only if its edges can be coloured so that
at every vertex of T the edges of T and of C there carry all four colours once each. In particular an isolated
low is bad exactly when its four highs get four colours, and one repeated colour at any vertex of a component
makes that component good.

**13.3 A swap at a low with four high neighbours (argued).** Let v be a low all of whose neighbours are high,
x one of them, lying in a 4-clique Q of highs, and w the other low neighbour of x. In every 4-colouring φ of
M − v, for each a in Q − x: either φ(w) = φ(a), or some low neighbour of a has colour φ(x). Otherwise
exchanging the colours of x and a gives a colouring in which v sees a repeated colour. Since φ(w) is one
colour, at least two members of Q − x have a low neighbour coloured φ(x).

**13.4 What did not close it.**
* Counting alone. The Kostochka–Yancey bound with the kernel inequality gives m1 ≤ m3 + 2 m4 and nothing for
  fours and triangles.
* Equalities by Shannon's theorem (§8). With triangles only, the low graph has at least 1.5 m3 − 2 components
  and each needs two highs of its own, so nearly every high must be used; the choice need not exist.
* A random colouring. Colouring the cliques independently, an isolated low with highs in four cliques is bad
  with probability 3/32, and a four meets eight lows, so the first moment gives 4-colourability only for small
  graphs and the local lemma does not apply. The same count says an obstruction made of fours and isolated
  lows needs at least six fours.
* Search speed. Adding the Gallai-forest clauses, Lemma F, the terminal-triangle exclusion and lazy kernel
  cuts to the SAT model changed the time for cliques (3,3,2) on 16 vertices from 210 s to 192 s; the kernel
  cuts alone made it slower (224 s). Controls: the new model reproduces the known lists (1, 2, 3 and 1 graphs
  for (2,2)@13, (2,1,1)@13, (4,4)@14 without the 4-clique condition, (4)@9 without it).

**13.5 Where a proof would have to work.** By Lemma F a counterexample has a low with three or four high
neighbours, and in the charge count of `docs/STATIC_SHORT.md` such lows carry negative charge, so the number of
exceptional places is no longer bounded and a finite case analysis like that one does not suffice. The tools
that survive are local: swaps inside a high clique (13.3), cuts, and the exact description of bad components
(13.2).

