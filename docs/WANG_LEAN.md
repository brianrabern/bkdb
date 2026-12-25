# Three Lean proofs of Borodin–Kostochka

The book proof can choose its holds by **one maximum**. The last
discharging step in the density proof can be written as **one edge
cut counted from both sides**. The changes on this branch preserve the
statements of the two final theorems. They leave the submitted paper
and the historical revisions alone.

## Which proofs?

| Proof | Entry point | How supports are separated |
|---|---|---|
| [Rabern–Vlessis I, c8d4eef](https://github.com/brianrabern/bkdb/tree/c8d4eef1e4d7485fb934286d2e9fc2df88d08602/proofs/bk9-core) | `BK9.borodin_kostochka` | Transport back to a reference state at a joint maximum |
| [Rabern–Vlessis II, e3e25de](https://github.com/brianrabern/bkdb/tree/e3e25def3e80efa27ac98379c74ecfb4031080b3/proofs/book) | `ThreeEdges.book` | Two maxima over balanced prescriptions on vertices |
| [Wang, Lean v1.0.0](https://doi.org/10.5281/zenodo.25596892) | `BK.borodin_kostochka_manuscript` | A matching of vertices, directed trails of indices and a maximum of the trail score |

The first two theorems use an upper bound $k$ on the maximum degree
and assume there is no $K_k$. Wang states the chromatic-number bound
directly. To pass from the former to the latter take
$k=\max\{\Delta,\omega+1\}$. Conversely, when $\Delta<9$ one needs
the easy small-degree case for the upper-bound formulation. For
$\Delta=k-1$ use Brooks' theorem (a complete component of order $k$
is excluded), and for $\Delta<k-1$ use greedy coloring.

Two different potentials occur in this comparison. The **partition**
cost in both bkdb proofs counts a tree of fours only if every node
extends to a five in the host, as in
[`Partition.Tree.node`](../proofs/bk9-core/Proof/Partition/Trees.lean).
Wang's `BK/Packing.lean` uses an optimal packing. In his tree formula
there is no such extension condition. For example an isolated four
in a host with no five contributes six to our side cost and seven
to his. In contrast, the **density** potentials below differ only
by a factor of two.

## 1. Density

Write $\rho(J)=9|V(J)|-4|E(J)|$. All three arguments use the same
specialization of Kostochka–Yancey to a 5-critical graph, with no
maximum degree restriction. An Ore graph has $\rho=5$. Otherwise $\rho\le2$.
In particular, for degrees four and five the latter is exactly
$\ell-h\le2$. There is no stronger general numerical bound in
Wang's formalization to substitute into the book's census.

* The two bkdb proofs share [CriticalDensity](../proofs/bk9-core/Proof/CriticalDensity.lean).
  The disjunction `CriticalOn.density_bound` gives both the non-Ore
  bound and the converse of the equality statement. In the book,
  [`Census.density`](../proofs/book/Count.lean) uses the non-Ore
  branch. In fact, the first proof uses the density bound to
  [force Ore witnesses at its joint maximum](../proofs/bk9-core/Proof/InactiveOre.lean).
  The book [excludes Ore witnesses at a minimum](../proofs/book/BookProof.lean)
  and uses density again for the [four-edge bound](../proofs/book/FourLowEdges.lean)
  and the census of the remaining graph. The extrema, families and
  conclusions differ.
* Wang's `KY/Density.lean` proves `KY.density` with potential
  $2\rho$. The main proof uses it in `Supplement/Paper.lean`
  through `PaperRoute.eight`. The packaged equality theorem
  `KY.theorem6` is separate. See the archive's `docs/DensityProof.md`
  and `evidence/dependency.log`.
* Wang minimizes order, then size, then maximizes the number of
  equal closed-neighborhood pairs. Sections 4–5 of his density guide use a
  two-pair coloring argument. Our [minimum](../proofs/bk9-core/Proof/DensityMinimum.lean)
  uses order and size alone. In [`DensityMinimum.twins_bound`](../proofs/bk9-core/Proof/DensityCloning.lean)
  an equal-size failure with low twins would itself be minimum,
  and twins have already been excluded in every such minimum.
  This saves a third minimization.

### A replacement for the end of Appendix B

Section 7 of Wang's `docs/DensityProof.md` groups the vertices outside all fours and uses the
incidence bound $e(A,B)\le |A|+2|B|$. The original bkdb proof
used the weaker $|A|+3|B|$. The book already proves the strict
estimate for nonempty $A\cup B$ in its incidence lemma and
[`CriticalOn.crossing_strict`](../proofs/bk9-core/Proof/KernelBound.lean).
Using that estimate in the density proof gives the following
short argument. Here a low has degree four and a high has degree at least five.
The two structural inputs are that every four-clique contains at
most one low and every low with a low neighbor lies on a four.

> Let $A,B$ be the vertices outside all fours of degrees four and
> five, respectively. Put $D=L\cup B$, where $L$ is the set of
> all lows, and let $U$ be its complement. A low in a four has
> three neighbors in $U$. Every neighbor of a vertex in $A$
> is high. Hence
> $$e(D,U)\ge3|L|+|A|-e(A,B)\ge3|L|-2|B|.$$
> A vertex of degree five in $U$ has at least two neighbors in
> $U$ on its four. For $d\ge6$ we have $d\le3(2d-9)$. Thus
> $$e(D,U)\le3\sum_{u\in U}(2d(u)-9).$$
> Comparing gives $3\rho(J)+|B|\le0$, a contradiction.

Here $d$ is degree in $J$. The stronger last inequality applies
under the two structural conclusions about fours in a hypothetical
minimum failure. It is not asserted for every non-Ore graph.
[`CriticalOn.density_cut`](../proofs/bk9-core/Proof/Discharging.lean)
proves it directly. The old public conclusion
`CriticalOn.discharging` follows immediately.

## 2. Support separation

In the first proof [`joint_exists`](../proofs/bk9-core/Proof/Partition/Joint.lean)
maximizes $|H_{\rm current}\cap B_{\rm reference}|$ among reachable
states after the declaration choice. An initiating exchange cannot
increase this overlap. [`Joint.starter`](../proofs/bk9-core/Proof/Partition/JointStarts.lean)
locates the starters on the reference side. Transport to that side
in [`Joint.separate`](../proofs/bk9-core/Proof/Partition/MobileIndex.lean)
excludes adjacency at different indices, giving
`Joint.start_separation`. Its hypotheses concern starters and
mobile rows. It does not directly give the book's assertion about
two releases witnessed in different respecting partitions.

Wang's `Supplement/Marks.lean` uses `Permitted.extend` and
`PaperMarks.room`. In `BK/Trails.lean` the matching consists of
actual ordered vertex pairs. Two pairs can induce parallel index
arcs. The certificate separates the open ends of directed trails.
The improvement can discard a trail and extend another, increasing
$\sum_T 3^{|T|}$. Theorem 5.5 applies in each feasible component
and in both orientations. The release witnessing the exchange and
the state realizing the new marks both matter.

The terminal-pair matching [later in the first proof](BK9_SKELETON.md)
serves another purpose. It constrains which pairs of highs can occur
during exchanges, after the Ore reduction.

The book supplies direct exchanges **before** choosing holds. In
[`System.send`](../proofs/book/Separation.lean) the count after
prescription finds a partner without giving up a hold. The two
conflict tests cover simultaneous releases and clear releases in
possibly different states. Both tests become weaker as the
respecting family shrinks, in the precise sense that every surviving
conflict was already present. This is the key to a shorter proof.

### A replacement for the selection paragraph

> Call an index live if it occurs on a remaining conflict. Choose
> a largest feasible balanced set of holds for which, on the live
> indices, $d=e_a-e_b$. Initially take $a=b$. If a conflict has
> an end of index $a$, give that end a minus and the other a plus.
> This replaces $a$ by the other index. Similarly for $b$, reversing
> signs. If neither occurs, all live differences vanish and we can
> start with any conflict in either order. In each case balance
> holds, so the prescription is feasible. No new index becomes live,
> contradicting maximality.

Equivalently, start empty and give priority to conflicts with an
unbalanced end. Prescribe against its imbalance. When all remaining
ends are neutral, start anywhere. Each step fixes two fresh vertices.

The equality means restriction of the **whole vector** to the live
coordinates. Neither $a$ nor $b$ needs to stay live. Dropping that
qualification would lose the argument when just one of them disappears.
[Holds.avoid](../proofs/book/HoldSets.lean) uses one maximum and the
same hypotheses as before. The rest of [separation](../proofs/book/SUPPORT.md)
is unchanged. In particular, the large and small carrier estimates
are still needed to justify an extension.

### Could Wang use it too?

For the separation conclusion, yes, at the level of the argument.
Keep his matching and maximize its size under the live-index condition.
Use Lemma 5.4 with the entire matching retained. The ends are fresh.
For his concrete family `Placed R E`, adding an oriented pair only
restricts the admissible placements. The lift of an offender to a
larger family is exactly the argument of `lift_offender` in
`Supplement/Marks.lean`, in either orientation. Thus the same
calculation gives no offender, and the component argument can proceed
with that matching. Monotonicity is extra information about these
placements, absent from the abstract `Trails.Room` interface.

This would prove the separation needed downstream. It would not
return Wang's maximum-score certificate. His Lean `Finish.Stage`
also carries a trail certificate. Changing that interface or
constructing the certificate separately would be required to use
this proof in his library. No change to his formalization is claimed.

## 3. Scope and checks

The historical revisions above identify the starting points. On this
branch both final bkdb declarations use the new cut. Only the second
uses the new choice of holds. The [book audit](../proofs/book/BookAudit.lean)
also checks that the original BK theorem is absent from its environment.
The [comparison trace](../proofs/book/CompareAudit.lean) is a separate
check that deliberately imports both proofs after that audit.
Run `bash proofs/book/check.sh --compare` from the repository root.
This tests dependencies on the current branch. It does not ascribe
the new lemmas to the historical commits.

For Wang I read release v1.0.0, including the sources, proof correspondence,
axiom audit and dependency log. The Zenodo archive MD5 was
`2291ce5893d2ff7582b69bcf725122e0`. Its main theorem's dependency
list includes `KY.density`, `BK.Index.room`, `BK.Index.room_flip`,
`BK.Trails.separation`, `BK.PaperMarks.anchored` and
`BK.Separation.separate`. These are checks against the released files,
not a local rebuild of the Wang project or a Lean equivalence between
the three formalizations.
