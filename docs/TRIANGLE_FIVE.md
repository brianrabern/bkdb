# Two stars force the same edge

**Result.** In the [three-board problem](TRIANGLE_SLACK.md#1-the-boards)
with at least four demands per target, two full extras and one
further selector with at most five uses never suffice. This holds
at every finite order, even with disjoint edges on a port. It
raises the lower bound in the independent selector case to **108
retained rows**. The lower bound on triangles stays at **55**.

## 1. What the replay needs

Use the [degree-four board](TRIANGLE_GROWTH.md#1-one-board).
Count incidences of all edges before choosing a port. A *star*
of a label is a vertex incident with that label on all three
ports. A clear cut separates demands and has a port of each
label with no crossing edge.

**Lemma.** If no background label has a star and at most one has
two edges on every port, there is a clear cut.

The [replay proof](TRIANGLE_REPLAY.md) assumed at most two
incidences per background label at each vertex. Here are the
changes needed to allow three or four on just two ports.

* A split guard port still cannot get its required blocker at its
  first neighbor from a background label. The [split count](TRIANGLE_GROWTH.md#3-disjoint-edges)
  therefore gives paths. The argument also permits a guard port
  with just its first edge. Treat it as a split with the second
  edge absent. In step 3 of that count no path through the
  blocker can then be spoiled by the absent edge.
* In the [five-incidence argument](TRIANGLE_REPLAY.md#why-five-suffice),
  no background label blocks a singleton. At the last step both
  missing ports of $L$ meet $u,v,q_3$. Pick one. It has an edge
  joining two of the three. If its other edge misses that pair,
  combine the two corresponding trials as before. Otherwise the
  other edge joins the third vertex to the pair. Combine **all
  three** trials. The disjoint option of $K$ now has both edges
  inside, and for the two path options either works. The three
  middles are full. Each of $u,v$ spends at least one contact on
  $K$ and two on $L$, so together they leave at most two. All
  these trials add the same demand.
* When a label blocks $\{m,t\}$ but clears $\{t\}$, it meets $m$.
  Indeed a port clear at $t$ can only start crossing at the new
  vertex. Interchange $m,t$ to get both contacts. This gives
  exactly the first step of [replay](TRIANGLE_REPLAY.md#2-with-three-demands-outside-we-need-eight)
  and the charge at distinct tips in the waiting-edge argument.
  Later steps already have at most two old live contacts in total.

This proves the lemma. In particular a mixed label with two
incidences on one port and a third on another causes no problem.

## 2. The remaining five uses

A full extra has six edges. If the two full extras share a color,
erase it and use [growth](TRIANGLE_GROWTH.md#4-three-colors).
Otherwise choose two candidate targets as in [the earlier reduction](TRIANGLE_REPLAY.md#5-choosing-a-target-and-counting-triangles).
For two singleton palettes take their colors. For a singleton
and a pair take both colors of the pair. Call the candidates 1
and 2. On either board at most one full background label remains
and all background labels except the further selector $Z$ are
monochromatic. Each color has at most two incidences at a vertex.

If $Z$ has an empty port, use the lemma. If it uses at most two
colors, choose a candidate leaving it monochromatic. Thus we
can assume all three colors occur. If a candidate
occurs twice or more, erasing it leaves at most three edges. Unless
a port empties, these are three singletons. A star on them can be
contracted along an edge of the color of its fourth incidence, if
present. Such an edge exists by the two-use bound. The far end
loses that color, so identification respects both bounds. Delete
$Z$ and apply the lemma. A candidate on a singleton port also
settles the problem immediately.

With just four uses, erasing a candidate also leaves at most
three edges, handled above. This leaves three edges of color 0,
one of color 1 and one of color 2. The latter two are on double ports. We may assume a
star of $Z$ on each candidate board by the lemma.

**Same double port.** Erase 1. A star sees the singleton of color
2, the original singleton of color 0 and an edge of the double
port of color 0. Identify the two ends of the color-2 singleton
and delete $Z$. At the star at most one incidence remains, of
color 2. At the other end at most one of color 2 remains. The
bounds still hold, so the lemma gives a clear cut.

**Different double ports.** Write the ports as
$$ (a,i),\qquad (b,j),\qquad (s), $$
where $a,b,s$ have color 0 and $i,j$ have colors 1 and 2 respectively.
On erasing 1 the star $w$ meets $s,a$ and therefore $j$, since
it cannot meet $b$ too. On erasing 2 the star $u$ meets $s,b$
and therefore $i$. Thus $w\ne u$ and **$s=wu$**.

On the board erasing 1, identify the ends of $s$ and delete $Z$.
At $w$ we lose three incidences, at $u$ at least two. The new
vertex has degree at most $(4-3)+(4-2)=3$. Only here can another
background label acquire a star. If so, the three incidences at
the new vertex are all of this label, one per port. Delete the
vertex and its edges. The label now has at most one edge per
port and no new star has appeared. Apply the lemma. Restore the
vertex on the side of the neighbor on the chosen port of that label.

In each identification the endpoints are nondemands, since on this
board demands have only their own guard edges. Discard loops and
keep parallel occurrences. A loop can cost a guard its second edge,
which §1 allows. Each clear cut lifts by putting the two identified
vertices on the same side and choosing the singleton at $Z$. This
completes the proof.

## 3. The row count and equality

Repeat [the terminal count](TRIANGLE_REPLAY.md#the-new-boundary)
with at most 107 retained rows. A five-use terminal guard would
force 14 ordinary guards, costing at least $15+6(14+2)=111$.
Thus all three terminal guards are full. A wrong sixth color
would force 13 ordinary guards, costing $18+6(13+2)=108$.
Consequently there are exactly twelve ordinary guards, two full
extras and at most five rows left. At most one further selector
can use all three ports. The preceding argument applies. A label
discarded in the minimization on one board can only remove a
possible blocker there. In particular stars found on two reduced
boards still use the same original edge $s$.

Thus at least 108 rows are needed. There are at least 37 stationary
triangles by $108\le3v-3$, and at least 18 selectors by the six
slots per selector. At 55 triangles both bounds are tight, all
selectors are full and there are 36 pairs of each color.

Here are further restrictions at equality.

* A wrong sixth color forces one extra ordinary guard. There can be
  only one such error, since each adds a clean port on the board
  erasing that sixth color. This would leave just two full extras.
  Choose a candidate board other than the board of the erring
  terminal's own color. The erring guard is deleted there and the third
  terminal guard has an empty port. The lemma gives a cut. If the
  extras share a color, erase that color instead and apply growth
  even if the erring terminal guard remains, since it loses at least
  one edge. The same argument excludes thirteen ordinary guards
  with all terminal colors correct.
* Thus twelve ordinary guards leave three six-use selectors.
  If all three are monochromatic the [earlier count](TRIANGLE_FOUR.md#5-adding-the-four-use-selector-to-two-full-extras)
  gives $12\le 3\cdot3$, impossible. This step uses the earlier
  projection tests. If two palettes intersect and the third is a
  singleton, erase a shared color. When those two palettes each
  have at most two colors, §1 applies directly.
* Consequently, up to permuting colors and selectors, the remaining
  palettes are
  $\{0\},\{0\},\{1,2\}$ or $\{0,1\},\{1,2\},\{2,0\}$,
  or one three-color palette with two disjoint nonempty palettes.
  Indeed a color in all three gives growth. Two palettes of size
  two intersect. With just one pair and two singletons, either a
  singleton meets the pair or both are its complement.
  In the first pattern the mixed label must have a star on board
  0. In the second each mixed label must have a star on its omitted
  board. In the third the three-color label must have a star on
  each of the two candidate boards of §2.

**Update.** [Two full labels on every board](TRIANGLE_STARS.md)
excludes these three families and raises the bound to 57 triangles.
Conjecture 12.1 remains open.

## 4. Verification boundary

[TripleReplay.lean](../proofs/bk9-core/TripleReplay.lean) proves
the marked path-board argument used here under `NoStar`
(every background label clears each singleton). The later
version needs only `ShortFree`, which follows by `NoStar.short`.
`Thin.noStar` recovers the old hypothesis as a sufficient condition.
The five-contact lemma is an input here. Its graph proof, including the
three-trial change in §1, and the reduction of splits are on paper.

[TripleFive.lean](../proofs/bk9-core/TripleFive.lean) checks the
two-board implication `Fork.forcedEdge` under the indicated
marked-board and port hypotheses, the degree accounting for both
identifications, lifting edge lists through identification, restoring
the isolated vertex, and the numerical bounds. The passage from
the colored graph to these hypotheses, the construction of the
contracted boards, the terminal reduction and the equality analysis
are on paper. The row bound is therefore recorded as argued.

    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleGrowth TripleReplay TripleFive; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
