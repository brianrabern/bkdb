# A candidate for the central lemma: critical graphs whose highs form cliques

**Conjecture 12.1 remains open.** See [the paper](../proofs/book/manuscript/paper.pdf)
for the statement and [the research branch](https://github.com/brianrabern/bkdb/blob/89f14e2250439731b89eb1f8737a29b343afdd51/docs/HIGH_CLIQUES.md)
for the later searches and exchange arguments. Sections 5 and 6 below
give the reduction to 3-connected graphs and the Lean result for high
components of order at most two.

### Repeated contacts and mixed families

[Counting repeated contacts on high triangles](https://github.com/brianrabern/bkdb/blob/89f14e2250439731b89eb1f8737a29b343afdd51/docs/TRIANGLE_PORTS.md)
gives two more results at every order. Let $G$ be $K_5$-free with
maximum degree at most five and with highs inducing disjoint triangles.

* When the low components are edges and each meets at most two
  high triangles, $G$ is four-colorable. The [Lean proof](https://github.com/brianrabern/bkdb/blob/89f14e2250439731b89eb1f8737a29b343afdd51/proofs/bk9-core/TriEdgeColor.lean)
  allows arbitrary repeated contacts and uses no density input.
  Different high triangles can omit different colors.
* Under 3-connectivity, the [mixed theorem](https://github.com/brianrabern/bkdb/blob/89f14e2250439731b89eb1f8737a29b343afdd51/docs/TRIANGLE_PORTS.md#a-mixed-three-color-theorem)
  permits paired leaves with one contact in each of three triangles
  or two contacts in one and one in another, together with certain
  two-triangle pieces without leaves. Lean takes the four-critical
  density bound as an explicit hypothesis.

The [examples](https://github.com/brianrabern/bkdb/blob/89f14e2250439731b89eb1f8737a29b343afdd51/research/blockers/mixed_masks.py) show why
three colors on the highs can fail even without common neighbors,
and why varying one triangle can be insufficient.
[Replay script](https://github.com/brianrabern/bkdb/blob/89f14e2250439731b89eb1f8737a29b343afdd51/proofs/bk9-core/verify-mixed.sh)

### Coloring through cycles of high triangles

[Two results at every order and two examples](https://github.com/brianrabern/bkdb/blob/bd48cb7805b28faa3bf2e1d6e084924665b7555b/docs/TRIANGLE_RINGS.md).
Consider a 3-connected $K_5$-free graph of maximum degree at most five
whose highs induce disjoint triangles. On each tiled low component
assume each vertex meets each high triangle at most once.

* If each tiled component meets at most two high triangles, the graph
  is four-colorable. The [Lean proof](https://github.com/brianrabern/bkdb/blob/bd48cb7805b28faa3bf2e1d6e084924665b7555b/proofs/bk9-core/TriTwo.lean)
  allows arbitrary overlaps between cycles.
* If each tiled component meets at most three high triangles and has
  at least two leaves, the graph is four-colorable. The [Lean reduction](https://github.com/brianrabern/bkdb/blob/bd48cb7805b28faa3bf2e1d6e084924665b7555b/proofs/bk9-core/TriPairs.lean)
  takes the four-critical density bound of Kostochka and Yancey as an
  explicit hypothesis.

These conditions are separate. A [15-vertex example](https://github.com/brianrabern/bkdb/blob/bd48cb7805b28faa3bf2e1d6e084924665b7555b/research/blockers/ring_examples.py)
shows why a simultaneous choice of agreements can fail even with
3-connectivity. The full triangle case remains open.
[Replay script](https://github.com/brianrabern/bkdb/blob/bd48cb7805b28faa3bf2e1d6e084924665b7555b/proofs/bk9-core/verify-ring.sh)

### Shared contacts in the triangle case

[What a blocked low component tells us](https://github.com/brianrabern/bkdb/blob/a06d900575b6aea17b40fda5aeb7429c8c450151/docs/SIGNED_CONTACTS.md)
tracks one color through the cut vertices of a low component.
When the highs use only three colors, any low tree without a
perfect matching extends. A single leaf can often handle the
remaining tree, even when several leaves need the same high.

The [spacing lemma](https://github.com/brianrabern/bkdb/blob/a06d900575b6aea17b40fda5aeb7429c8c450151/proofs/bk9-core/TriSpacing.lean)
gives a Brooks argument in the auxiliary graph. If no edge lies
in two triangles, vertices of degree above three can have
arbitrary degrees provided they are pairwise at distance at
least four. The [two-leaf lemma](https://github.com/brianrabern/bkdb/blob/a06d900575b6aea17b40fda5aeb7429c8c450151/proofs/bk9-core/TriEnds.lean)
allows adjacent shared highs by precoloring whole triangles.

A [forest of agreements](https://github.com/brianrabern/bkdb/blob/a06d900575b6aea17b40fda5aeb7429c8c450151/proofs/bk9-core/TriClusters.lean)
suffices to coordinate the precoloring. Existence of suitable
choices in every critical graph remains open. The note includes
a four-colorable example where the highs must use all four colors.
[Replay script](https://github.com/brianrabern/bkdb/blob/a06d900575b6aea17b40fda5aeb7429c8c450151/proofs/bk9-core/verify-signed.sh)

### The third exit

Suppose the highs induce disjoint triangles and each outside
vertex meets each triangle at most once. In a hypothetical
$K_5$-free 5-critical graph of maximum degree five, any low
blank can reach **two distinct triangles** each admitting at
least four departures, including the return.

[Four departures force ten boundary edges](https://github.com/brianrabern/bkdb/blob/8e3c45864cff16388df3f592e9f1f3b2ec189e79/docs/THIRD_EXIT.md)
proves the local count even if all four departures land in one
low component. Forbidding moves only at triangles where every
reachable entry is thin keeps their claims separate from the
first triangle's exit components. The two triangles with four
departures may still share components. The full triangle case
remains open.

[Local Lean theorem](https://github.com/brianrabern/bkdb/blob/8e3c45864cff16388df3f592e9f1f3b2ec189e79/proofs/bk9-core/TriTen.lean) ·
[Second triangle theorem](https://github.com/brianrabern/bkdb/blob/8e3c45864cff16388df3f592e9f1f3b2ec189e79/proofs/bk9-core/TriSecond.lean) ·
[Replay script](https://github.com/brianrabern/bkdb/blob/8e3c45864cff16388df3f592e9f1f3b2ec189e79/proofs/bk9-core/verify-third.sh)

### The ninth contact

In a hypothetical $K_5$-free 5-critical graph of maximum degree
five whose highs induce disjoint triangles, start with any
four-coloring except for one low blank. Ordinary slides can
reach a wall or an entry with at least four departure edges,
including the return. If each outside vertex meets a triangle
at most once, this forces **three distinct new lows** on
separate runs with the same first slide.

[Paying for the ninth contact](https://github.com/brianrabern/bkdb/blob/3400c09b2df7d62bf96763ded384700979cb1633/docs/NINTH_CONTACT.md)
explains why the two-exit case cannot persist. Forbidding two
moves keeps four contacts out of reach. Two disjoint low
components supply eight units of boundary against seven.
The fourth departure can disrupt the swaps that separate
the components. The full triangle case remains open.

[Lean theorems](https://github.com/brianrabern/bkdb/blob/3400c09b2df7d62bf96763ded384700979cb1633/proofs/bk9-core/TriEscape.lean) and
[verification script](https://github.com/brianrabern/bkdb/blob/3400c09b2df7d62bf96763ded384700979cb1633/proofs/bk9-core/verify-nine.sh).

### High triangles

[Moving a blank through a high triangle](https://github.com/brianrabern/bkdb/blob/b39ba2f57c7f184a10e756f696e71ef7759433b9/docs/TRIANGLE_SLIDES.md)
gives a partial result at every order. Suppose the degree-five vertices
induce disjoint triangles in a graph of maximum degree at most five.
A common neighbor of a triangle sees all three of its vertices.
Suppose each triangle has at least two common neighbors, or has
one of degree four that completes it to a four-clique with single
contact from outside. In the latter case its fourth neighbor must
be low and cannot be a common neighbor of any high triangle.
Then the only 5-critical graph in this class is $K_5$.

[Lean checks the theorem and reduction](https://github.com/brianrabern/bkdb/blob/b39ba2f57c7f184a10e756f696e71ef7759433b9/proofs/bk9-core/TriCore.lean).
For the coloring problem we can remove all triangles with two or
more common neighbors. If four-coloring is impossible, start with
a proper four-coloring except for one low blank. Through any
incident triangle the blank can reach another low in at most
three slides except at
[one specific configuration](https://github.com/brianrabern/bkdb/blob/b39ba2f57c7f184a10e756f696e71ef7759433b9/proofs/bk9-core/TriBlank.lean).
With single contact there are [two distinct exits](https://github.com/brianrabern/bkdb/blob/b39ba2f57c7f184a10e756f696e71ef7759433b9/proofs/bk9-core/TriFork.lean).
The full triangle case remains open.

[Reproduce the verification](https://github.com/brianrabern/bkdb/blob/b39ba2f57c7f184a10e756f696e71ef7759433b9/proofs/bk9-core/verify-tri.sh)
with Lean, Lean4Lean and Nanoda.

### Four-cliques with arbitrary edges among the lows

**The four-clique case of Conjecture 12.1 is proved at every order.**
Suppose $G$ has maximum degree at most five, its degree-five vertices
induce a disjoint union of four-cliques, and every vertex outside
each such clique has at most one neighbor in it. Then $G$ is
four-colorable if and only if it contains no $K_5$. In particular,
the only 5-critical graph in this class is $K_5$.

[Moving a blank through the low vertices](https://github.com/brianrabern/bkdb/blob/eeaa56ea70562d306777c68a200bd6473d1bc636/docs/LOW_SLIDES.md)
counts the boundary of a whole low component. Two mobile ports
prevent different high cliques from claiming the same component.
When two exits from one high clique could leave a deficit, enter
a low four-clique from opposite sides. A third vertex would have
to see two different forbidden colors.

Lean checks the [critical and coloring theorems](https://github.com/brianrabern/bkdb/blob/eeaa56ea70562d306777c68a200bd6473d1bc636/proofs/bk9-core/LowGraph.lean).
The [verification script](https://github.com/brianrabern/bkdb/blob/eeaa56ea70562d306777c68a200bd6473d1bc636/proofs/bk9-core/verify-low.sh)
also replays the proofs with Lean, Lean4Lean and Nanoda. The full
conjecture allows smaller high components and mixtures of orders.

### One extra blank

**The independent-low, four-clique case is proved at every order.**
Let $G$ have maximum degree at most five. Suppose the vertices of degree
at most four are independent and the degree-five vertices induce a
disjoint union of four-cliques. If each vertex outside each such clique
has at most one neighbor in it, then $G$ is four-colorable.

[The argument](https://github.com/brianrabern/bkdb/blob/667d0d9c9cf99b6922e68449273234ef462586d3/docs/ONE_EXTRA_BLANK.md) starts a search at
each of the six rows on a wall. If every search fails, the count
allows at most two starts per wall. The same argument gives a repair
from one rainbow with at most two blanks. The stronger requirement
of one blank throughout remains open.

Lean checks the [finite-graph theorem](https://github.com/brianrabern/bkdb/blob/667d0d9c9cf99b6922e68449273234ef462586d3/proofs/bk9-core/ClearGraph.lean)
and the [repair theorem](https://github.com/brianrabern/bkdb/blob/667d0d9c9cf99b6922e68449273234ef462586d3/proofs/bk9-core/ClearRepair.lean).
The [verification script](https://github.com/brianrabern/bkdb/blob/667d0d9c9cf99b6922e68449273234ef462586d3/proofs/bk9-core/verify-clear.sh)
includes replays with Lean, Lean4Lean and Nanoda.
This supersedes the earlier size bounds for colorability in this case.

### Kempe exchanges at a wall

[A support cannot transpose the vetoes of a wall](https://github.com/brianrabern/bkdb/blob/21673ac0504afa137f252c5ef95dcc8b78caf2d6/docs/WALL_KEMPE.md).
In the fully occupied four-clique model, any single recoloring of a
support between trapped minima preserves every outside veto on every
wall panel. A movable support has a choice of Kempe exchange on just
one or three vertices, after choosing the initial clique permutations.

On a shortest route to such a row, the exchange releases the last
veto. If repair fails, an earlier link breaks at a clique that keeps
its permutation, its veto color and another support. We still need to
continue along that other branch. See the [Lean proof](https://github.com/brianrabern/bkdb/blob/21673ac0504afa137f252c5ef95dcc8b78caf2d6/proofs/bk9-core/KempePanel.lean)
and the [local example](https://github.com/brianrabern/bkdb/blob/21673ac0504afa137f252c5ef95dcc8b78caf2d6/research/blockers/kempe_fork.py).

### Where a veto chain must branch

[Branching and copying](https://github.com/brianrabern/bkdb/blob/81cec4fb7eb4739dc21a8a3ec9204da18326c891/docs/VETO_BRANCH.md)
give single-rainbow repair through **39 fully occupied four-cliques**.
A unique support survives a single edit elsewhere that keeps the veto
and creates no wall. Even with several supports, at least one survives
if the forbidden color stays the same.

At a wall panel, losing every old support requires two cliques to
exchange the colors they forbid. The edited row and the panel row
share a port in exactly one of those cliques. Lean checks
[the branching lemma](https://github.com/brianrabern/bkdb/blob/81cec4fb7eb4739dc21a8a3ec9204da18326c891/proofs/bk9-core/VetoBranch.lean),
[the swap](https://github.com/brianrabern/bkdb/blob/81cec4fb7eb4739dc21a8a3ec9204da18326c891/proofs/bk9-core/VetoTurn.lean)
and [the repair bound](https://github.com/brianrabern/bkdb/blob/81cec4fb7eb4739dc21a8a3ec9204da18326c891/proofs/bk9-core/VetoCopy.lean).
[A local example](https://github.com/brianrabern/bkdb/blob/81cec4fb7eb4739dc21a8a3ec9204da18326c891/research/blockers/veto_swap.py)
realizes the exchange. The general case remains open.

### Following a veto back to a wall

[Counting the rows that hold vetoes in place](https://github.com/brianrabern/bkdb/blob/aa0dc80dbd25650ffa719b9d52373be0b0244a15/docs/VETO.md)
gives a single-rainbow repair through **28 fully occupied four-cliques**
and at every order when the row–clique incidence graph has no cycle
of length at most 36. The same limits of one rainbow at a time and
two exceptional rows per switch apply.

Even with short cycles, chains from wall panels in a trapped minimum
reach at least six rows that can each change color with the walls
unchanged. A change at the end of a shortest chain lifts the last
veto, but an earlier veto must lose one support and retain another.
The general width-one repair problem remains open. Lean checks
[the local changes](https://github.com/brianrabern/bkdb/blob/aa0dc80dbd25650ffa719b9d52373be0b0244a15/proofs/bk9-core/Veto.lean),
[the count](https://github.com/brianrabern/bkdb/blob/aa0dc80dbd25650ffa719b9d52373be0b0244a15/proofs/bk9-core/VetoCount.lean),
[the short return](https://github.com/brianrabern/bkdb/blob/aa0dc80dbd25650ffa719b9d52373be0b0244a15/proofs/bk9-core/VetoTrail.lean)
and [the lost link](https://github.com/brianrabern/bkdb/blob/aa0dc80dbd25650ffa719b9d52373be0b0244a15/proofs/bk9-core/VetoChange.lean).

### Eliminating one rainbow

[The first-visit count](https://github.com/brianrabern/bkdb/blob/ca5aa91cdb57abc7b0633f818f9299831f644661/docs/RAINBOW.md)
gives an all-orders repair test for fully occupied four-cliques.
Choose a missing color at each nonrainbow row. If at most one clique
has six identical entries on three ports, we can remove the rainbow
with at most one rainbow and two exceptional rows per switch.
[Through nine cliques](https://github.com/brianrabern/bkdb/blob/ca5aa91cdb57abc7b0633f818f9299831f644661/proofs/bk9-core/RainbowCount.lean)
this is always possible, without any test on the initial colors.

At every order, failure forces two disjoint six-row sets in a reachable
state with the same rainbow. Each has five individually forced rows.
Lean checks [the local transfer](https://github.com/brianrabern/bkdb/blob/ca5aa91cdb57abc7b0633f818f9299831f644661/proofs/bk9-core/RainbowDoor.lean),
[the first visits](https://github.com/brianrabern/bkdb/blob/ca5aa91cdb57abc7b0633f818f9299831f644661/proofs/bk9-core/RainbowSearch.lean)
and [simultaneous rigidity](https://github.com/brianrabern/bkdb/blob/ca5aa91cdb57abc7b0633f818f9299831f644661/proofs/bk9-core/RainbowWall.lean).
The general single-rainbow problem remains open.

### Simultaneous blanks

[How many branches must stay open?](https://github.com/brianrabern/bkdb/blob/8b8b0bae9606a8d82d1bc3dad7942f0b0f4d9ed2/docs/WIDTH.md)
gives an [exact test in Lean](https://github.com/brianrabern/bkdb/blob/8b8b0bae9606a8d82d1bc3dad7942f0b0f4d9ed2/proofs/bk9-core/JointWidth.lean)
for reaching a specified coloring with at most $k$ blanks.
[The layered examples](https://github.com/brianrabern/bkdb/blob/8b8b0bae9606a8d82d1bc3dad7942f0b0f4d9ed2/proofs/bk9-core/BranchWidth.lean)
need only the initial blank. A grid family shows that insisting on
the fewest changed agreements can force arbitrarily many simultaneous
blanks, even when a one-blank detour exists. Lean checks
[the grid obstruction](https://github.com/brianrabern/bkdb/blob/8b8b0bae9606a8d82d1bc3dad7942f0b0f4d9ed2/proofs/bk9-core/GridWidth.lean)
under local hypotheses. The construction and schedules are on paper.

For $n$ independent lows in the fully occupied case, given a full
solution, a random intermediate coloring gives a route to it with
at most $n/10+O(\sqrt{n\log n})$ blanks. The
[local estimate](https://github.com/brianrabern/bkdb/blob/8b8b0bae9606a8d82d1bc3dad7942f0b0f4d9ed2/proofs/bk9-core/Tenth.lean) is in Lean.
The probability argument is on paper. A constant bound for unrestricted
repairs remains open.

### One agreement for two

[The trade and its limits](https://github.com/brianrabern/bkdb/blob/87c19c704dab18de05a51792baaec6ec97fb5a2b/docs/REOPEN.md)
give an exchange when an agreeing row supports unique vetoes at two
cliques on one side and lies on no 4- or 6-cycle of the remaining
incidence graph. At girth at least eight the guaranteed number of
agreements improves to $(n-4)/4$. For prescribed repairs in general,
settling even one disagreement can require changing arbitrarily many
previously agreed values. Lean checks [the trade and count](https://github.com/brianrabern/bkdb/blob/87c19c704dab18de05a51792baaec6ec97fb5a2b/proofs/bk9-core/Trade.lean),
[the induction](https://github.com/brianrabern/bkdb/blob/87c19c704dab18de05a51792baaec6ec97fb5a2b/proofs/bk9-core/Layer.lean)
and [the fully occupied examples](https://github.com/brianrabern/bkdb/blob/87c19c704dab18de05a51792baaec6ec97fb5a2b/proofs/bk9-core/CloseLayer.lean).

### Persistent walks

[An eight-row example and a two-row improvement theorem](https://github.com/brianrabern/bkdb/blob/35c3f58f49d010248d0d6061c536e5289f55c89d/docs/PERSISTENT.md)
show why a repair may have to reopen an agreement. A directed walk
survives all clique permutations in the example. In the fully occupied
case, if two repairs agree on fewer than $(n-4)/23$ of the $n$ lows,
changing at most two differing rows suffices to gain an agreement.
The threshold improves to $(n-4)/7$ if any two remaining cliques
share at most one low. Lean checks [the example](https://github.com/brianrabern/bkdb/blob/35c3f58f49d010248d0d6061c536e5289f55c89d/proofs/bk9-core/Persistent.lean),
[the local exchange](https://github.com/brianrabern/bkdb/blob/35c3f58f49d010248d0d6061c536e5289f55c89d/proofs/bk9-core/Pressure.lean)
and [the two bounds](https://github.com/brianrabern/bkdb/blob/35c3f58f49d010248d0d6061c536e5289f55c89d/proofs/bk9-core/Marks.lean).

### When a repair branches

[The local obstruction and the splice test](https://github.com/brianrabern/bkdb/blob/28b622d246a19851cffe6f50f0667b6c807f35ad/docs/FORK.md)
extend the one-blank analysis to four-cliques. An unrestricted move
needs two erasures exactly when the other three ports each see two
copies of the color just placed. With restricted support, a minimal
local repair changes at most three rows. Each may take any color
different from its old one at this clique. In two closest repairs,
every differing low lies on a directed walk between the two requirements.
Lean checks [the local results and schedule](https://github.com/brianrabern/bkdb/blob/28b622d246a19851cffe6f50f0667b6c807f35ad/proofs/bk9-core/Fork.lean)
and [the splice and walk theorems](https://github.com/brianrabern/bkdb/blob/28b622d246a19851cffe6f50f0667b6c807f35ad/proofs/bk9-core/Splice.lean).

### Brooks with one blank

[The literature comparison](https://github.com/brianrabern/bkdb/blob/615ec9e1c349fbdc19f125cfa5041bfd1a4b3efe/docs/BROOKS_ROUTES.md)
distinguishes Landon's short proofs, covers the seven proofs in the
survey with Cranston, and traces earlier sliding arguments to Srinivasan
and to Panconesi and Srinivasan.

[Two proofs of Brooks](https://github.com/brianrabern/bkdb/blob/615ec9e1c349fbdc19f125cfa5041bfd1a4b3efe/docs/BLANK.md)
lead to [a path lemma for lists](https://github.com/brianrabern/bkdb/blob/615ec9e1c349fbdc19f125cfa5041bfd1a4b3efe/docs/CHASE.md).
Every inclusion-minimal repair of a one-blank degree-list coloring
can be carried out by sliding along a simple path. Lean checks
[the first Brooks proof](https://github.com/brianrabern/bkdb/blob/615ec9e1c349fbdc19f125cfa5041bfd1a4b3efe/proofs/bk9-core/Blank.lean),
[the puzzle and Catlin](https://github.com/brianrabern/bkdb/blob/615ec9e1c349fbdc19f125cfa5041bfd1a4b3efe/proofs/bk9-core/Slides.lean),
[the repair lemma](https://github.com/brianrabern/bkdb/blob/615ec9e1c349fbdc19f125cfa5041bfd1a4b3efe/proofs/bk9-core/Chase.lean),
[list domination](https://github.com/brianrabern/bkdb/blob/615ec9e1c349fbdc19f125cfa5041bfd1a4b3efe/proofs/bk9-core/Dominate.lean)
and [the local form](https://github.com/brianrabern/bkdb/blob/615ec9e1c349fbdc19f125cfa5041bfd1a4b3efe/proofs/bk9-core/ChaseLists.lean).
The logarithmic length estimate is on paper.

[The six-contact argument](https://github.com/brianrabern/bkdb/blob/615ec9e1c349fbdc19f125cfa5041bfd1a4b3efe/docs/SIX_DOORS.md)
now allows lists and gives a [precoloring test](https://github.com/brianrabern/bkdb/blob/615ec9e1c349fbdc19f125cfa5041bfd1a4b3efe/research/blockers/precolor.py)
for some families with seven or eight contacts, including fully
occupied examples. Lean checks [the return argument](https://github.com/brianrabern/bkdb/blob/615ec9e1c349fbdc19f125cfa5041bfd1a4b3efe/proofs/bk9-core/SixDoors.lean)
and [the theorem for local constraints](https://github.com/brianrabern/bkdb/blob/615ec9e1c349fbdc19f125cfa5041bfd1a4b3efe/proofs/bk9-core/SixRules.lean).
The graph reduction and precoloring applications are on paper.
The unrestricted case remains open.

### Saving a color at many vertices

[The argument](https://github.com/brianrabern/bkdb/blob/69f52740fc400740098672d54037d488654300af/docs/SPARE.md)
extends the two-neighbor step in Brooks' theorem to many last vertices.
For independent lows and high four-cliques it gives a forest test and
an obstruction with at most two unused internal edge ends.
A second argument colors every instance where lows can be grouped
by the four cliques and the pairs of ports they read, with each clique
serving at most two groups. The original two-bit rank test can fall
arbitrarily far short on this family. The unrestricted case is open.

Lean checks [the simultaneous choices](https://github.com/brianrabern/bkdb/blob/69f52740fc400740098672d54037d488654300af/proofs/bk9-core/Spare.lean),
[the Brooks step](https://github.com/brianrabern/bkdb/blob/69f52740fc400740098672d54037d488654300af/proofs/bk9-core/SpareBrooks.lean),
[the test and obstruction](https://github.com/brianrabern/bkdb/blob/69f52740fc400740098672d54037d488654300af/proofs/bk9-core/SpareFour.lean),
[the local exchanges](https://github.com/brianrabern/bkdb/blob/69f52740fc400740098672d54037d488654300af/proofs/bk9-core/SpareExchange.lean)
and [the grouped case](https://github.com/brianrabern/bkdb/blob/69f52740fc400740098672d54037d488654300af/proofs/bk9-core/SpareGroups.lean).
The global exchange argument is partly on paper.
[The examples](https://github.com/brianrabern/bkdb/blob/69f52740fc400740098672d54037d488654300af/research/blockers/spare.py) check both constructions.

### Repeated colors and the rank-two obstruction

[The new proof](https://github.com/brianrabern/bkdb/blob/187aee7aa8d2bb610ec7bf6e7b3f7a99832b91af/docs/PAIR_RANK.md)
excludes a maximum rank-test shortfall of incidence rank two in a
reduced counterexample. It also rules out paired supports at every
rank. The stronger test lets us force a pair of equal colors while
preserving both coordinate parities at every low.

Lean checks [the local extensions](https://github.com/brianrabern/bkdb/blob/187aee7aa8d2bb610ec7bf6e7b3f7a99832b91af/proofs/bk9-core/PairCover.lean),
[the pivot argument and twin repair](https://github.com/brianrabern/bkdb/blob/187aee7aa8d2bb610ec7bf6e7b3f7a99832b91af/proofs/bk9-core/PairRank.lean)
and [the simultaneous translations](https://github.com/brianrabern/bkdb/blob/187aee7aa8d2bb610ec7bf6e7b3f7a99832b91af/proofs/bk9-core/ParityShift.lean).
The graph reductions and matrix arguments remain partly on paper.
The [repair script](https://github.com/brianrabern/bkdb/blob/187aee7aa8d2bb610ec7bf6e7b3f7a99832b91af/research/blockers/pair_rank.py)
and [translation solver](https://github.com/brianrabern/bkdb/blob/187aee7aa8d2bb610ec7bf6e7b3f7a99832b91af/research/blockers/parity_shift.py)
verify their output colorings. The general case with unpaired
supports of rank at least three remains open.

### Two bits at every order

[The binary rank test](https://github.com/brianrabern/bkdb/blob/7f458599029f860659c0ff70cfbb1a0c44605cc6/docs/TWO_BITS.md)
gives a sufficient condition for four-colorability in the independent-low,
four-clique case. It splits the lows between two linear systems. An
extension lemma removes six or more lows seeing the same four cliques.
Any counterexample must still violate the rank test after these reductions.

[The solver](https://github.com/brianrabern/bkdb/blob/7f458599029f860659c0ff70cfbb1a0c44605cc6/research/blockers/two_bits.py)
constructs colorings and reports rank obstructions. A rank obstruction
can occur in a colorable graph, as the six-clique example illustrates.

Lean checks [the representative theorem and selection steps](https://github.com/brianrabern/bkdb/blob/7f458599029f860659c0ff70cfbb1a0c44605cc6/proofs/bk9-core/RankChoice.lean)
and [the coloring construction and local estimates](https://github.com/brianrabern/bkdb/blob/7f458599029f860659c0ff70cfbb1a0c44605cc6/proofs/bk9-core/TwoBit.lean).
The matrix interpretation, determinant argument and probabilistic
extension remain on paper.

### Reopening fourth-color choices

[The new exchange argument](https://github.com/brianrabern/bkdb/blob/69fae05b4f572e88ffa2939e19b80c7d99eaf696/docs/TRIANGLE_REOPEN.md)
proves the independent-low, four-clique case through 55 cliques.
A counterexample would need **at least 56 cliques and 336 vertices**.

We can change several earlier fourth-color choices simultaneously.
To reopen a fixed choice, first minimize the number of cliques
where all four ports are allowed. This permits a switch that
enlarges the cover. At equality we can restore the old cover size,
forcing more distinct outside neighbors than there are lows left.

Lean checks [the simultaneous exchanges](https://github.com/brianrabern/bkdb/blob/69fae05b4f572e88ffa2939e19b80c7d99eaf696/proofs/bk9-core/TripleReopen.lean)
and [the cover count and equality lemmas](https://github.com/brianrabern/bkdb/blob/69fae05b4f572e88ffa2939e19b80c7d99eaf696/proofs/bk9-core/TripleFixed.lean).
The graph reductions and some counting remain on paper. The bound
uses four-critical density and earlier finite checks.

### Counting the fourth-color choices together

[The cumulative bound](https://github.com/brianrabern/bkdb/blob/b9e3e67da55d64ad3c48c3326b422c58d57de9c2/docs/TRIANGLE_LEDGER.md)
gave the previous minimum of **33 cliques and 198 vertices**. At every order, if no pair of
rows can lower the Hall deficiency $D$, previously chosen cliques
must still meet the obstruction in at least $6D$ contacts.

Lean checks [the tight-set argument and numerical bounds](https://github.com/brianrabern/bkdb/blob/b9e3e67da55d64ad3c48c3326b422c58d57de9c2/proofs/bk9-core/TripleLedger.lean)
and [the Ore boundary calculation](https://github.com/brianrabern/bkdb/blob/b9e3e67da55d64ad3c48c3326b422c58d57de9c2/proofs/bk9-core/TripleFragments.lean).
The result also uses graph arguments on paper, the Kostochka–Yancey
theorem and the earlier finite checks.

### Choosing the fourth color

[Choosing the fourth color by Hall's theorem](https://github.com/brianrabern/bkdb/blob/b3a701ec3d7e2108a764bab9c925472f2a5bec25/docs/TRIANGLE_MARRIAGE.md)
gives a coloring criterion at every order in the special case of
independent lows and four-cliques of highs. The original argument gave a
minimum of **18 cliques and 108 vertices**, up from 90.

Lean checks [the coloring theorem on port data](https://github.com/brianrabern/bkdb/blob/b3a701ec3d7e2108a764bab9c925472f2a5bec25/proofs/bk9-core/TripleMarriage.lean)
and [the tight-set lemmas and numerical implications](https://github.com/brianrabern/bkdb/blob/b3a701ec3d7e2108a764bab9c925472f2a5bec25/proofs/bk9-core/TripleDeficit.lean).
The bound also uses paper arguments, the four-critical edge bound
and the earlier exhaustive check through six triangles.

### Three mixed stationary rows

[Three mixed rows marking two terminals](https://github.com/brianrabern/bkdb/blob/4fd57f264a891cec47442a8ff2ae6b9dd661bccc/docs/TRIANGLE_OWNERS.md)
proves repair in that case at every finite order. A second turn
at a singly marked terminal sharpens the forest count. In the
last case a single auxiliary selector represents all selectors
other than the root guard.

Lean checks the [two-owner count](https://github.com/brianrabern/bkdb/blob/4fd57f264a891cec47442a8ff2ae6b9dd661bccc/proofs/bk9-core/TripleOwners.lean)
and [replays the final repair plans](https://github.com/brianrabern/bkdb/blob/4fd57f264a891cec47442a8ff2ae6b9dd661bccc/proofs/bk9-core/TripleOwnerCases.lean).
The reduction to these data uses a paper argument and a
[Python enumeration](https://github.com/brianrabern/bkdb/blob/4fd57f264a891cec47442a8ff2ae6b9dd661bccc/research/blockers/one_owner.py).

[Turning connected groups of agreeing ends](https://github.com/brianrabern/bkdb/blob/8b363acaffea00ccd490d13f79299fce3fa28a3e/docs/TRIANGLE_GROUPS.md)
proves repair at every finite order with one marked terminal,
and with three marked terminals when the three agreeing pairs
form a connected graph. Among systems with three mixed stationary
rows, only the disconnected case with all three terminals marked
remains open.

Lean checks the [group turn and incidence census](https://github.com/brianrabern/bkdb/blob/8b363acaffea00ccd490d13f79299fce3fa28a3e/proofs/bk9-core/TripleGroups.lean)
and [local exchanges and forest bounds](https://github.com/brianrabern/bkdb/blob/8b363acaffea00ccd490d13f79299fce3fa28a3e/proofs/bk9-core/TripleCluster.lean)
on normalized data. The reduction to those data is a paper argument.

### Two mixed stationary rows

[Turning the agreeing ends together](https://github.com/brianrabern/bkdb/blob/669f314f7bd7ece6d409d27e91977da49adf4379/docs/TRIANGLE_TWO_ROWS.md)
rules out the last two-row case at every finite order. Count each
turn lost to an earlier guard as an extra mark. The count leaves
just the root. If neither marked terminal can turn first, the
positions of their remaining contacts allow a joint turn.

[TripleTwoRows.lean](https://github.com/brianrabern/bkdb/blob/669f314f7bd7ece6d409d27e91977da49adf4379/proofs/bk9-core/TripleTwoRows.lean)
checks local restrictions, the count on normalized data and the
final turns. The translation from the original rows remains a
paper argument. A trap now requires **at least three mixed
stationary rows**.

### Stationary third entries

[How many turns must the stationary rows forbid?](https://github.com/brianrabern/bkdb/blob/5144a6f6ab311b9fce6c035043a6306f0fdc4b7f/docs/TRIANGLE_BOUNDARY.md)
extends the forest argument below. Allow rows entirely on stationary
triangles. Let $k$ count those using two colors. Each marks the two
triangles whose entries agree. Let $t$ count how many of the three
terminals of the rainbow row receive a mark.

A trap requires **$t\le k$ and $k+t\ge4$**. One mixed stationary
row never suffices. With two, this bound leaves only the case of two
marked terminals, settled above. Monochromatic stationary rows are unrestricted.

[TripleBoundary.lean](https://github.com/brianrabern/bkdb/blob/5144a6f6ab311b9fce6c035043a6306f0fdc4b7f/proofs/bk9-core/TripleBoundary.lean)
checks local color choices, counts and the equality argument on
normalized data. Deriving those data from the triangle system and
assembling the exchanges remain paper arguments.

### Independent selectors at every finite order

[Returning along a branch](https://github.com/brianrabern/bkdb/blob/5144a6f6ab311b9fce6c035043a6306f0fdc4b7f/docs/TRIANGLE_RETURN.md)
proves that component exchanges can repair a single rainbow row
whenever every retained row has an agreeing stationary pair and
an independent selector. The two-use bound includes the rainbow
row. This supersedes the earlier 127-triangle lower bound.

The proof grows a forest from the three terminals. Each owner has
four edges on doubled ports and just one single edge. Somewhere
outside the forest, more than three doubled edges arrive per single
edge, or only doubled edges arrive. There a failed exchange either
extends the forest or gives a way to return to a root. The key
move is to turn an earlier selector together with its owner.

[TripleReturn.lean](https://github.com/brianrabern/bkdb/blob/5144a6f6ab311b9fce6c035043a6306f0fdc4b7f/proofs/bk9-core/TripleReturn.lean)
checks the forest count, local color choices, iteration on normalized
stages and the timing of simultaneous turns. Translating the original
system into these stages and assembling the certificates into a repair
remain paper arguments.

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

