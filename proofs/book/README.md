# A partition proof of the Borodin–Kostochka conjecture

**Brian Rabern and Chris Vlessis**

[Why does the vertex shuffle work?](SHUFFLE_TALK.md) is a ten-minute introduction to the v3 draft.

[Where does an exit lead?](COMMON_BLANK.md) keeps both sides four-colourable with one blank. The same coloured side admits four alternatives. Following an exit that misses the blank leads to a second five-clique disjoint from the first.

[What does a closed shuffle preserve?](SMALL_CUTS.md) gives a cut-counting proof inspired by Wang's cycle-rank paper. No bridge or fixed vertex separates surviving neighbours of the incoming vertex. The counting lemma works at any cut threshold.

[What can we delete throughout the shuffle?](BLOCK_CUTS.md) gives a short colouring proof for a whole fixed four-clique. If a fixed edge separates incoming contacts, the same two vertices supply a two-edge cut at some reachable departure.

[Keep just one pair](FOUR_TESTS.md) tests one wing at a time. In the two-blank case a witness missing a seat must connect the two exterior blanks, and every connecting path faces a restriction from each of the four seats.

[When must every witness keep the four?](KEEP_ROW.md) follows a row across changes elsewhere in the sink. A single exterior vertex causing clashes cannot dislodge the row. For each alternative colour, at most two exterior Kempe components control all eight contacts.

[What can one spare do?](TWO_BLANKS.md) counts at most two lost blanks across all departures for one spare. When a single departure loses both, four interchangeable pairs have identical palettes in every colouring of the exterior. Their eight contacts lie in eight different fixed components.

[One colouring for all the witnesses](SINK_COLOURING.md) transports one release colouring throughout the sink. At a minimum of the number of fixed blanks, each spare can open blank components for at most two departures in total, even across different witnesses.

[What a returning obstruction remembers](ROW_CYCLE.md) proves that the complete row returns with an offered core. Recurrent exchanges force a directed cycle inside one clique. A three-position graph shows why the degree and cut tests are insufficient, and a common colouring rules out that model.

[What survives a change of position?](TRANSPORT.md) compares witnesses that never occur together. Each hole adds one exit to a transported witness. At a minimum, a union with fewer than two exits must contain a different hole for every offered spare. This gives a conditional colouring criterion tested at one position.

[Which witnesses can coexist?](WITNESS_UNION.md) proves that two overlapping, incomparable supports with at most eleven exits between them trap every witness they meet inside their union. It also gives a single position where every witness with an offer misses every minimal support with at most three exits.

[Put any return last](UNSEEN.md) counts all offered spares across all rows without a connected erasure. For a single old witness, each shortage of old exits forces disagreements between the chosen returns, even after we set aside any one return as a source.

[A release can pay only once](EXTERIOR.md) strengthens the common exterior bound to two releases **per spare in every attached exterior**. It works at a local minimum of the number of minimal obstructions. The proof starts with a colouring lemma for every palette size. Deleting a connected set of low vertices cannot disconnect a critical graph.

[Four neighbours together or one common pair](COMMON_PAIR.md) shows how all blocked replacements share a pair of components after one connected erasure. In the shuffle, if no old exit survives, a single exterior component must contain at least half as many releases as there are spares.

[What one piece can force](AGREEMENT_CUT.md) compares replacements in a single colouring. Separated triples must miss the same colour. The note also gives a short proof of Brooks by transpositions and a mixed cut theorem for every palette size.

[Leave one arrival free](FREE_ARRIVAL.md) gives two Ore separation theorems for multiple feeders. A triangle can protect a component with its own certificate colour. Disjoint agreements give a second way to protect all the outer components at once.

[A terminal class needs two neighbours](TWO_FEEDERS.md) proves an Ore separation if a single outside low component supplies all arrivals at a terminal class of any size, assuming each high meets exactly two low components and the highs induce triangles. [The earlier cut calculation](JOINTS.md) explains the weight equality behind the proof.

[One colour certifies extension](ONE_COLOUR.md) proves an Ore separation when the simple graph of low components has a leaf or there are at most three low components, assuming each high meets exactly two.

[Three moves to the same spare colour](THREE_TRIALS.md) rules out a high triangle joining the same two low components, even along odd bridge paths. More generally, the three branches cannot meet again away from their source.

[Why a third return is impossible](LINK_CIRCUITS.md) proves an Ore separation when each high meets exactly two low components and no double contact closes an odd path of low bridges.

[Which repeated contacts can cancel?](REPEATED_CONTACTS.md) gives a sufficient condition for an Ore separation when the highs induce triangles. It allows dependent boundary equations.

[What does a boundary force?](BOUNDARY.md) gives a four-colouring theorem for arbitrary connected low components with four single contacts each. [Read the note](boundary/boundary.pdf), especially pages 7–8.

**Research branch** · [What survives a vertex shuffle?](SHUFFLE.md) gives the new proof of the non-Ore endgame. [Where do we still need density?](BALANCE.md) isolates one inequality for 3-connected graphs. [Splitting four-edge cuts](CUTS.md) gives a further reduction. [Counting the lows](FOURS.md) explains what those cuts buy us and where the argument stops. [Two bits on the high triangles](BIT_TRIANGLES.md) gives a simultaneous colouring argument beyond the cut count. [Two arrows for a cycle](TWO_TAILS.md) rules out all mixtures of low cycles and trees of four-cliques when the highs form triangles. [Two tails for a low edge](LOW_EDGE_ARROWS.md) allows identifications alongside arrows and gives a Hall condition for low edges. [What a failed reservation tells us](HALL_CORE.md) repairs a one-place shortage and shows why cuts alone cannot settle larger ones. [Rotate the differences](ROTATE_PAIRS.md) gives a colouring theorem for paired and unpaired contacts and forces a binary dependence in any remaining obstruction. [More singles than triples](SINGLETONS.md) removes the independence requirement for balanced row differences, including at high fours. [A five-clique cannot come back](CHASE_FIVE.md) uses a directed first-return argument to colour comparisons with two outgoing arrows per vertex. [Colour the return](OPEN_FIVES.md) uses a repeated colour to settle two five-cliques together and allows forced agreements alongside the paths. [Two arrows with a common head](FORK_ROWS.md) removes the disjointness assumption and handles repeated contacts on low cycles. The manuscript below still presents the earlier argument.

[Colour the crowded part first](REVERSE_HALL.md) and [What a low cycle pays for](CYCLE_PACKING.md) turn Hall's condition into bounds for selected low components. [Six contacts, two bits](SIX_CONTACTS.md) shows that if the lows form cycles, some high must see an entire low triangle, even with high four-cliques. [Colour one high last](ONE_VETO.md) bounds the repeated contacts in arbitrary low components.

[Revised paper (PDF)](manuscript/paper.pdf) · [Submission files](manuscript/ARXIV.md) · [Proof skeleton (PDF)](manuscript/paper-skeleton.pdf) · [Annotated proof (PDF)](manuscript/book.pdf) · [LaTeX](manuscript/README.md)

[Lean theorem](BookProof.lean) · [Lean audit](BookAudit.lean) · [Paper audit](manuscript/AUDIT.md) · [Check script](check.sh) · [The moving nine](ROTATION.md)

**The Lean proof is complete.** For every integer $k\ge9$, every finite
simple graph of maximum degree at most $k$ without a $k$-clique admits
a proper $(k-1)$-colouring. The final theorem is `ThreeEdges.book`.
It uses the shared local lemmas and higher-degree reduction in
[`bk9-core`](../bk9-core/README.md). The audit rejects imports of the
previous proof of BK and checks the axioms.

We learned of Wang's preprint after completing the first Lean proof for every
degree at least nine. This second proof combines ideas from his endgame with ours.
See the [timeline and source revisions](../../docs/WANG_MAP.md#timeline).

The [comparison with Wang’s Lean release](../../docs/WANG_LEAN.md)
explains the new cut and support proofs. Run `bash check.sh --compare`
from this directory to check the dependencies of both bkdb proofs.

[Count the cut twice](SHUFFLE.md#two-cuts-at-first-return), once
on each side of the replacement. A return requires two releasing
lows. With [exactly two exits](SHUFFLE.md#when-only-two-edges-remain)
both must miss the departing high and its replacement. The
[bridge colouring](PERSISTENCE.md#precolouring-two-vertices-outside-a-tree)
removes critical density from the trial test and persistence.
[Choosing which triangle to peel](PEEL.md) removes it from the
entire Ore argument.

[Hold one high across](SIMULTANEOUS.md) whenever two active
highs mark the same vertex. This disables the other high. Once
the marks are distinct, [two places per low](Count.lean) leave room
for at most one releasing low. This step still uses critical density.
The argument uses local common trials and has no permanent spare places.

For the last step, [free the two tips](STATIONARY.md) of a stationary
nine. Count all the tips that can appear, according to their exchange
labels and according to the seven fixed vertices of their nines.
[The two counts](ROTATION.md) force eleven vertices that can be
coloured last.

## Earlier seven-page note · *Three edges are not enough*

[PDF](three-edges.pdf) · [LaTeX](three-edges.tex) · [Conditional Lean theorem](Book.lean)

This is a shortened endgame for Borodin–Kostochka using the partition
lemmas of [Wang, arXiv:2612.33470v1](https://arxiv.org/abs/2612.33470v1).
The theorem in the note covers every integer k ≥ 9. The note cites
the partition results through Lemma 7.6, including the matching in
Theorem 5.5. It uses the spare choices of §8.3 and the first count of
Lemma 8.2, and cites [Kostochka–Yancey, Theorem 6](https://arxiv.org/pdf/1408.0846#page=3).
It does not invoke Wang’s final conclusion.

## The shortcut

* **Pages 2–3.** Work in a sink component of the allowed moves.
  At the first return, the old vertices shared with the returning
  witness have a small edge boundary. This settles the Ore case using
  the terminal move and the shape list. See also the earlier
  [Ore cut note](../../docs/WANG_CUT.md).
* **Pages 4–5.** A spare that excludes a low vertex also excludes
  every fixed neighbour of that vertex. Record distinct edges to these
  absent vertices by arrows between spare places. If two highs choose
  equal or adjacent lows, one exchange can move the first vertex
  of a shorter path to the front of a longer one, or create a loop.
  The extremal diagram separates the choices. No history of charges
  or separation along arbitrary paths of lows is needed.
* **Page 6.** Stop the density count as soon as every low is covered.
  Every covered low is fixed. A suppressed four would have produced
  two releasable lows, so there were no suppressions. A move now
  excludes two of the departing high's five neighbours. At most three
  edges can cross the cut at first return. Every 5-critical graph
  needs at least four.
* **Page 7.** The independent-set inequality and the induction on k.

## Lean statements

* [`ThreeEdges.book`](BookProof.lean) and [`ThreeEdges.book_finite`](BookAudit.lean)
  are unconditional. The latter accepts a finite vertex type in any
  universe. [`no_ore_minimum`](BookProof.lean) proves that minimizing
  the number of Ore supports eliminates them all.

* [`BK9.borodin_kostochka`](../bk9-core/AllDegrees.lean) is unconditional.
  It uses the original partition proof at nine, the strengthened kernel
  inequality and the direct extension count above nine.
* [`ThreeEdges.borodin_kostochka`](Book.lean) assumes `PartitionInput`.
  This file imports neither `BK9Proof` nor `AllDegrees`. It derives the
  conclusion for all k ≥ 9 from the partition data, including the walks
  on both sides. The final proof bypasses this input by minimizing Ore supports before using the board.
* [`ThreeEdges.from_local`](Construction.lean) reduces that input further
  to `LocalInput`. The new [support argument](SUPPORT.md) uses one
  maximum over sets of prescribed vertices. It proves separation from
  local exchange and carrier hypotheses, without choosing a matching.
* [`ThreeEdges.from_geometry`](Construction.lean) uses `GeometryInput`.
  The [initial supply argument](SUPPLY.md) chooses the family before
  separation, using arrows between labels.
* [`ThreeEdges.from_named`](NamedFrame.lean) uses `NamedInput`.
  [Reading the labels from one partition](CARRIERS.md) constructs
  the carrier labels, identifies the permitted partners and gives a
  direct count for carriers of order seven or eight. These reductions
  go beyond the PDF.
* [`ThreeEdges.from_supply`](Supplied.lean) uses `SuppliedInput`.
  [Count the vacancy twice](VACANCY.md) proves the exchange supply
  at orders five and six. The shorter proof now has the initial
  supply at every clear release, without a vacancy-route hypothesis.
* [`ThreeEdges.from_actions`](Crossed.lean) uses `ActionsInput`.
  [Four places on either side](CROSSED.md) proves the other exchanges
  and constructs the division. The selection of separated supports
  and clustered potential vertices is now proved in Lean.
* [`ThreeEdges.from_boards`](Motion.lean) uses `BoardsInput`.
  [The tree left behind](PERSISTENCE.md) constructs persistent trials
  and return walks. [Rows at a sink](SINK_ROWS.md) classifies the
  groups of adjacent highs, including nonclear groups,
  and proves qualification and exclusion.
* [`ThreeEdges.from_witnesses`](WitnessBoard.lean) uses `WitnessInput`.
  [Local choices](SIMULTANEOUS.md) give the exchange rules directly
  on the reachable positions in the sink.
  The alternatives concern one witness at a time.
* [`ThreeEdges.from_ore`](LocalGeometry.lean) uses `OreInput`.
  [The local witness argument](LOCAL_GEOMETRY.md) proves the full
  non-Ore census and reduces the Ore case to order nine with no
  releasable low or a true-twin obstruction at any order.
* [`ThreeEdges.from_nine`](NineOnly.lean) uses `NineInput`.
  [The last split](TWINS.md) excludes the true-twin obstruction at
  every order. Only the nine with no releasable low remains.
* [`ThreeEdges.Support.Policy.from_rotation`](NineEndgame.lean) uses
  `RotationInput`. [Moving a stationary nine](STATIONARY.md) gives
  two trials at either tip and reduces the problem to a closed
  family with exact disjoint replacements.

## Reading the new proof

1. [`Book.lean`](Book.lean) uses the shared
   [sink lemma](../bk9-core/Proof/Partition/Terminal.lean). A position with no witness cannot take the first
   step of its path home. Apply this on each side in turn. During the
   second walk a graph homomorphism at each step pulls the first
   colouring back to the new side. Combine the two palettes.
2. [`BookEndgame.lean`](BookEndgame.lean) proves `Board.clear`, the assertion
   that some reachable position has no witness. An Ore witness supplies
   a terminal move. A non-Ore witness supplies a partition of its highs
   and marks on its lows. The next three steps rule them out.
3. [Exchanges](Exchanges.lean) proves simultaneous separation. Holding
   one high across excludes its marked contact from every respecting
   witness. This disables another high marking that same contact.
   [One outstanding debt](ThreeEdges.lean) suffices.
4. [Count](Count.lean) uses the [bound on lows](BALANCE.md)
   and the [strict incidence inequality](../bk9-core/Proof/KernelBound.lean).
   A low has two places. A mark uses one, seeing the independent set
   uses one and on a designated triangle each designated neighbor
   uses one. At most one low outside the triangles can be unmarked.
   At most two lows can have at most one high neighbor each.
5. [Walk](Walk.lean) stops at the first return. [Return.two_cuts](Return.lean)
   counts both cuts around the replacement. Together they need eight
   edges, at most five of which can meet the replacement. Each
   releasing low contributes at most two. The Ore cases still use the
   one-cut bound and a separate argument for a two-vertex shore.

## Building the partitions and finishing the proof

`Construction.lean` obtains a filled primary minimum, applies the
separation theorem, and proves that a swap initiated by a witness high
preserves colourability on the opposite side.

* [`Complete.swap_iff`](Direct.lean) reduces a direct exchange to
  testing for a five-clique. [`Policy.labels`](CarrierLabels.lean)
  proves the six cross-state label laws. [`Policy.trial_iff`](SameLabel.lean)
  identifies the permitted partners from the reference partition.
* [`Policy.extend_gap`](VacancyFill.lean) proves that a primary pair
  with one vacancy and backed records extends, after moves, to a full
  minimum preserving its clique records and enlarging its upper set
  weakly. [`Policy.mobile_of_clear`](SmallSupply.lean) then reduces
  mobility at a release to clearance.
* [`Policy.supply_family`](Supplied.lean) provides a nonempty family
  under the score $\sum (p+1+\epsilon-q)_+$, with $\epsilon=1$
  on fully permitted fives and zero elsewhere. At orders five and six
  $q\ge p+1$ by [the vacancy count](VACANCY.md). At orders seven
  and eight use the [direct count](CanonicalRows.lean). Every clear
  release has enough permitted partners, and the exchanges stay
  within this family.
* [`Policy.selection`](Crossed.lean) starts with a maximum set of
  represented clique sixes and proves `Crossed` for the resulting
  division. [`Selected.moves`](RowMoves.lean) gives actual legal
  steps for a row of clear witness highs after the holds.
* [`Domain.persistent`](Persistent.lean) keeps the whole set of
  trials available along any walk of the specified moves.
  [`Trial.sees`](TrialLaw.lean) applies even when the trial source
  is outside the witness. [`Selected.active`](ActiveRow.lean) supplies
  the spares and produces actual first-return walks with the capacity
  bound on the overlap of the old and returning witnesses.
* [`Selected.group_cases`](SinkRows.lean) starts with an edge of
  highs and gives the reserved triangle or a persistent
  domain with one fewer spare than members. [`Ready.qualifies`](Qualification.lean)
  supplies two qualifying contacts. [`Ready.excludes`](BoardMoves.lean)
  and [`Ready.full_row`](FullRows.lean) prove exclusion and preservation
  of the full group.

* [Simultaneous](Simultaneous.lean) uses ordinary positions in the sink.
  [BoardWitness](BoardWitness.lean) constructs the marks and proves
  that a return requires two releasing lows if the old remainder is
  four-colorable.

[`balanced_shape`](LocalGeometry.lean) supplies [`LocalShape`](LocalShape.lean)
for every non-Ore witness. A live high marks two private neighbors if it
is a detachable endpoint and two qualifying neighbors otherwise.
[`ore_nine`](NineOnly.lean) reduces all Ore witnesses at
a sink to [one stationary nine-vertex configuration](TWINS.md#what-remains).

[Two replacements per tip](NinePair.lean) and the
[representative count](NineCount.lean) force an independent set of
four representatives of one type. [The list argument](NinePalette.lean)
excludes the resulting configuration, completing the proof.

## Checking

Use the Lean 4.37.0 toolchain pinned in `../bk9-core`. From the repository
root, fetch Mathlib once, then run the script.

    (cd proofs/bk9-core && lake exe cache get)
    proofs/book/check.sh

The script builds the shared dependencies and checks all 119 files
in a temporary directory. It prints the intermediate reductions, the
two unconditional theorem types and the axiom audits. Only `propext`, `Classical.choice`
and `Quot.sound` occur. The standalone [`ThreeEdges.lean`](ThreeEdges.lean)
imports only Std.

To check the original proof separately, run

    (cd proofs/bk9-core && lake build && lake env lean Audit.lean)
