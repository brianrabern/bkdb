# A simultaneous Brooks argument

The idea is to turn the problem around. Choose one triple to receive a
repeated color in each low component. We do **not** decide which two
vertices in a triple should agree. What we choose instead is one of
the cliques that the triple meets.

## The theorem

Partition a finite set of positions into cliques of size at most four.
A row is a set of three positions meeting at least two cliques.
We want distinct colors within each clique and a repetition in each row.

**Theorem.** Suppose the rows can be assigned distinct cliques, each
meeting its row. Four colors suffice unless two rows have the form

$$\{t,a,b\},\qquad \{t,c,d\},$$

where $a,b,c,d$ are four distinct positions of a single clique.

The exception really is impossible. The color of $t$ would have to be
on both halves of a four-clique. In particular there is no exception
for cliques of order at most three. There is no bound on how many
times a position occurs.

[Lean theorem](../proofs/bk9-core/AgreementOwners.lean) ·
[Application to Conjecture 12.1](../proofs/bk9-core/AgreementMarriage.lean)

### Proof

Call a row's assigned clique its owner. Ignore unused positions, which
we can always color at the end. Count an incidence for each position
in each row, with multiplicity across rows. Induct on the number of rows.

**Three incidences everywhere.** If every used clique has at least
three incidences, then every one has exactly three. Indeed the number
of used cliques is at least the number of rows.

Add one new vertex for each row and join it to its three positions.
The new vertices are independent. At a position in a clique with $s$
used positions the degree is at most

$$ (s-1)+(3-(s-1))=3,$$

since the other $s-1$ positions each use an incidence. There is no
four-clique. The old cliques have at most three used positions and
the three neighbors of a new vertex do not form a triangle.
By Brooks the graph is three-colorable. Discard the new vertices.
Each row sees at most two colors, as desired.
[Lean](../proofs/bk9-core/AgreementCubic.lean)

**One or two incidences.** Let $Q$ be a used clique with at most two.
If it meets only one row, delete that row, solve the rest and give
one of its positions in $Q$ the color of a position outside $Q$.
If two rows use different positions of $Q$, delete both and solve
the rest. Each position has at least two choices. If the other two
positions in its row agree then any color works, and otherwise
either of their two colors works. Choose distinct colors.

**The merge.** Suppose two rows use the same position $x$ of $Q$.
Write them $\{x,a,b\}$ and $\{x,c,d\}$. We only need a repetition
among $a,b,c,d$. Indeed if one pair already agrees, use $x$ to
satisfy the other. Otherwise there is a color common to both pairs.

If a position occurs in both pairs, this is automatic. Otherwise
the four positions meet at least two cliques by the excluded pattern.
Drop both rows and replace them by a triple from these four.
Retain the owner $P$ of one of the two rows that is different from
$Q$. This is possible since the owners are distinct.

Choose $u$ among the four in $P$ and $v$ in a different clique $R$.
For the third position there are two choices. **At most one choice
creates the exception.** Any conflicting old row must be entirely
in $P,R$ and so must be owned by $R$, since we kept $P$.
There is at most one such row. Its doubled clique and singleton
are fixed. If both choices conflicted with it, the doubled clique
would contain the two positions of the old double, one of $u,v$,
and both alternatives. That makes five.

Thus induction applies, and the repetition on the new row allows us
to color $x$ and finish. $\square$

[Choice of triple](../proofs/bk9-core/AgreementTrim.lean) ·
[Restoring the two rows](../proofs/bk9-core/AgreementMerge.lean)

## What this buys in the conjecture

Work in a least counterexample, with high cliques as the position
classes. For a low component $D$, let $P(D)$ consist of **all** high
cliques meeting some mixed triple of high neighbors of a single
vertex of $D$. A triple is mixed if it meets at least two cliques.
Different possible triples in the same component can offer different
cliques.

If a family of components satisfies Hall's condition on the $P(D)$,
give each its own clique and then choose any witnessing triple.
The exception above is impossible since no vertex outside a high
four-clique sees two of its members. The theorem gives a repetition
in every chosen component simultaneously. Each can be colored toward
that repetition. The repetitions survive arbitrary changes in the
other high cliques.

Consequently in every least counterexample some nonempty family
$\mathcal J$ has

$$
\left|\bigcup_{D\in\mathcal J} P(D)\right| < |\mathcal J|.
$$

Moreover, if deleting $D$ leaves a family satisfying Hall's condition,
then **every pair of high neighbors in different cliques at a vertex
of $D$ lies entirely among the cliques offered by the others**.
Otherwise solve the others and permute a free clique to give the
pair the same color.

These are [Least.arrange, Least.shortage and Least.escape](../proofs/bk9-core/AgreementMarriage.lean).
For three components with nonempty offers this forces all mixed
pairs onto the same two high cliques, even pairs at vertices with
just two high neighbors. Each nonempty offer has size at least two,
so a deficient family has to be the whole family. This is
[Least.threeNarrow](../proofs/bk9-core/AgreementMarriage.lean).

The [three-component argument](THREE_OFFERS.md) finishes that case
on paper. The general shortage is still open. For example a cycle
has no triple to offer. A repetition is sufficient for coloring a
component, and the [whole-block test](CONJECTURE_12_1.md) also
recognizes extensions without repetitions.

## Checking the proof

In the research worktree run the following from `proofs/bk9-core`.

~~~sh
lake build LowSplit ForcedEdge StaticColour
lake env bash verify-agreement.sh
~~~

The owner theorem is formalized using a starting injection of each
clique into four colors. It assumes no coloring of the rows. For the
application, the starting injection follows by deleting the lows.
