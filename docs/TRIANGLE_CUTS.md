# Alternating exchanges across a cut

Start with properly colored disjoint triangles. Each row reads one port
from each of three different triangles. Each port occurs at most twice.
Suppose just one row $r$ reads all three colors. Can we repair it by
[component exchanges](TRIANGLE_EXCHANGES.md), keeping every other row good?

**Theorem.** Delete $r$. Suppose the remaining system can be split into
single triangles by repeatedly cutting across at most two rows. Then an
alternating sequence of exchanges breaks one of the three paths, and one
last exchange repairs $r$.

At each split we partition the triangles in the current piece into two
nonempty sets. A row crosses if it meets both sets. Recurse using only the
rows internal to each side. A batch may exchange two colors on a union of
components. Consecutive batches can be taken to fix different colors.
The theorem asserts existence of a sequence. Arbitrary choices can cycle.

This works at every order. For example, the triangles can be ordered so
that each is last in at most two retained rows. The theorem also allows
cuts with large pieces on both sides. The order restriction in the
[earlier three-swap result](TRIANGLE_SWITCHES.md) is gone here, but we
need the cut hypothesis and do not bound the number of swaps.

The general question and Conjecture 12.1 remain open.

[Counting fixed ports](TRIANGLE_PINS.md) extends the three-swap check
through six triangles. In a trapped system on eight or more triangles,
some triangle must have every port change color relative to the defect
over the reachable colorings.

## 1. The board of six permutations

Take a cut with at most two retained rows crossing it. Color each side
internally. We may permute the color names on the right by $p$.

On either side of a crossing row record the color of a lone port, or
the missing color of two differently colored ports. If the two agree,
leave the entry blank. A blank makes the row good. Otherwise two entries
$a,b$ forbid precisely the square $p(b)=a$ on a three-by-three board.

**Lifting lemma.** Any two legal colorings whose restrictions are connected
by exchanges on each side separately are connected by exchanges on the
whole system. Neither side needs to have all its colorings connected.

*Proof.* First hold both sides fixed up to the names on the right. On
the six permutations, moves by transpositions form $K_{3,3}$, with even
and odd permutations on opposite sides. Each forbidden square deletes
one vertex of each parity. Up to two squares leave a connected graph.

Now follow a single exchange on the left fixing color $z$. We need legal
permutations on the right before and after it that send the same right
color $y$ to $z$. Each nonblank left entry stays equal to $z$ or stays
different from $z$ if it remains nonblank. For a blank at one end of
the step, temporarily copy the entry from the other end. We may discard
a constraint blank at both ends or blank on the right.

If some left entry is $z$, choose $y$ different from the right entries
of both constraints. Its square is then harmless. Otherwise choose $y$
equal to the right entry of the first constraint, making that square
harmless. In either case we have prescribed one square and have at most
one other square to avoid, different from the prescribed one. At least
one of the two completions works at each end of the step.

Move to the chosen first permutation using connectivity of the board.
Make the left exchange and the change of right permutation simultaneously.
The positions of $z$ are unchanged throughout this simultaneous step.
Repeat along the left path. Now do the same with sides interchanged.
Whole-side renamings are themselves paths on a side in isolation, so the
second path can start with the renaming left by the first. A final
adjustment of names reaches the desired coloring. □

To see why this is a component argument, suppose two legal colorings
have the same positions of $z$. Each triangle either stays put or swaps
the other colors. Each link in the graph fixing $z$ joins an agreeing
pair with singleton $z$. Swapping at exactly one end would spoil its row.
Thus the change is constant on each component. Consecutive batches fixing
the same color can be combined since their endpoints still agree on its
positions.

## 2. The induction

Call a port *spare* if it is used at most once in the current piece.
Prove the following four statements together for the retained system.

1. There is a coloring.
2. All colorings are connected by exchanges.
3. Any two distinct ports can be made different.
4. Two spare ports in different triangles can be made equal.

These hold for one triangle. At a split, the board gives existence and the
lifting lemma gives connectivity. If two specified ports are on the same
side, any coloring on that side extends by a permutation on the other, so
the remaining claims pass up by induction.

Let $x,y$ be on opposite sides. A crossing row can be switched off by
making its pair agree. Both members of the pair are spare in their child
piece, since the crossing row was removed there.

To make $x,y$ different, switch off one crossing row and forbid the
square making $x,y$ equal. At most two squares are forbidden, so we can
do this.

To make spare $x,y$ equal, prescribe the square matching them. If the two
crossing rows have their pairs on opposite sides, switch off both. If
both pairs lie on the left, at most one of the two lone ports on the
right can be $y$. Switch off that row if present, or either row otherwise.
On the right, make the remaining lone port different from $y$ by (3).
The remaining forbidden square therefore differs from the prescribed one.
The case with both pairs on the right is symmetric. A single crossing row
can just be switched off. □

The ports of $r$ are spare after its deletion. By (4) a solution exists,
and by (2) we can reach it. Stop immediately before the first repair.
The two entries that are about to agree must be in different components
for the color held fixed in that step. This is the missing path.
Exchanging on just one endpoint's component finishes the proof.

## 3. What survives without a recursive decomposition

The lifting lemma applies to **any single cut** with at most two retained
rows, even if neither piece can be split again.

* If the defect is wholly on the left, every repair sequence there lifts.
  A smallest trapped system therefore has no such cut.
* If the defect crosses, suppose it persists throughout the reachable
  colorings. Take independently any reachable coloring on each side.
  The two retained rows and the defect must forbid **one complete row
  or column** of the permutation board. In particular there are exactly
  two retained crossing rows, and none of the three pairs can ever agree
  in its own side's component.

Indeed, all legal relative permutations for the retained rows are
reachable by the lifting lemma. To block all six permutations the three
squares must each exclude two, without overlap. Two squares in different
rows and columns occur together in a permutation. Thus the three must
form a line. The same side has the three equal entries for all choices,
since either side's coloring can be changed independently.

For example, if a triangle of the defect meets only two other rows, its
three occurrences must use three different ports. The three outside pairs
must always use the same two colors as one another, even after arbitrary
legal exchanges on the remainder. If a triangle of the defect meets
fewer than two other rows the defect can immediately be repaired.

## 4. Why an arbitrary pair is harder

Here is a limitation on extending the induction. With just three triangles
take the five good rows

    A0B0C0   A0B0C1   A1B1C0   A1B2C2   A2B2C1

Add the row `A2 B1 C2`. Every port now occurs exactly twice. At
`012 201 021` this last row is rainbow. The entries A2 and B1 can
**never** be made equal by exchanges keeping the first five rows good.
Yet `012 021 120` is legal and makes them equal. And the defect is
easy to repair via a different pair. Exchange 1 and 2 on B and C,
giving `012 102 012` with A2 equal to C2.

For a short proof, suppose they agree. Normalize A to 012. If B0 is 1
then B2 is 0. The first two rows force C2 to be 2, spoiling the fourth
row. Hence B is 021. The third and fifth rows now force C2 to be 0.
The first, second and fourth rows link A to B for all three choices of
fixed color, since their singleton colors are C0, C1 and C2 respectively.
So A and B undergo the same permutation at the next step. The equality
persists, and reversibility proves the claim.

This refutes the stronger spare-pair assertion for unrestricted systems.
In particular we cannot choose an arbitrary one of the three paths
in advance and insist on breaking that path. The question is whether
at least one path can always be broken.

## Lean verification

* [TripleCuts.lean](../proofs/bk9-core/TripleCuts.lean) proves the permutation
  board lemmas, including synchronization and the line condition.
* [TripleJoin.lean](../proofs/bk9-core/TripleJoin.lean) proves lifting,
  the cut obstruction, the four simultaneous induction claims and escape
  for a recursively split board.
* [TripleBreak.lean](../proofs/bk9-core/TripleBreak.lean) proves constancy
  on link components, compression to alternating batches and the missing
  path in the original system.
* [TriplePair.lean](../proofs/bk9-core/TriplePair.lean) verifies the
  five-row example and its invariant.

The Lean input is a recursive split certificate. A leaf carries the three
ports of a triangle. At a node each crossing row is represented by a pin
and a pair, with blanks padding unused rows. The spare label is deliberately
permissive. It is lost if a child already lost it or if both crossing
rows use the port as a pin. Every physically spare port keeps its label.
The passage from a given decomposition to this representation is the
paper argument above. The final theorem takes the port map and decoding
of legal board colorings as hypotheses, including agreement of readings
and goodness of every retained row. It does not find a decomposition.

From the repository root, using the project's Lean and Mathlib versions,

    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleKempe TripleCuts TripleJoin TripleBreak TriplePair; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
