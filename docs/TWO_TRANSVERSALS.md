# Two low components and the choice of one color

This is a paper deduction from the
[whole-block test](CONJECTURE_12_1.md) and the
[single-contact lemma](../proofs/bk9-core/AgreementSignal.lean).
The [continuation](MIXED_LEAF.md) now rules out two components.
It uses the same protection argument and formalizes the needed
exchange lemmas in [Lean](../proofs/bk9-core/AgreementPeers.lean).

Pad each high clique to four places with empty slots, distinguished
from one another. A transversal chooses a place in each clique. Four
disjoint transversals are exactly a coloring of the highs together
with an assignment of the unused colors to the empty slots. Ignore
the empty slots when taking neighbors.

Let $F_D$ consist of the transversals that **fail** the whole-block
test on a low component $D$. Thus using any member of $F_D$ as one
color class guarantees we can color $D$. The remaining problem is
to choose four disjoint transversals meeting every $F_D$.

Suppose there are exactly two low components $D,U$. Both families
are nonempty by criticality. They have no common member, and every
member of one meets every member of the other. Otherwise complete
one common transversal, or two disjoint ones, to four by filling
each clique independently. We could then color both components.

## A forced choice

Suppose a vertex of $D$ sees highs $a,b$ in one clique and $y$ in
another. **Every member of $F_U$ contains $y$ and avoids $a,b$.**

Indeed, for any two high neighbors in different cliques, a member
of $F_U$ must contain exactly one. If it contains both, the repeated
color solves $D$. If it contains neither, give them the same second
color and complete the coloring. Apply this to $a,y$ and $b,y$.
The choices of $a$ and $b$ are mutually exclusive.

## Single contacts are now expensive

In this setting, **every high with just one neighbor in $U$ belongs
to a high four-clique**.

Suppose instead that $q$ has one neighbor in $U$ and that there is
an empty slot in its clique. We construct two colorings of the highs
in which the first color classes differ on the real vertices only
at $q$. In both colorings $D$ has a repeated color at the specified
vertex.

* If $q$ is outside the clique of $y$, omit $y$ from both first
  classes. In the clique of $q$ choose $q$ in one class and the
  empty slot in the other. Complete each transversal arbitrarily.
  In each case at least one of $a,b$ is outside it. Give that high
  and $y$ the same second color.
* If $q$ is in the clique of $y$, include $a$ in both first classes
  and again switch $q$ with an empty slot. If $y$ is present we
  already have a repetition. When $y$ is absent give $y,b$ the
  same second color.

Here completing a transversal means choosing a first-color position
in the remaining cliques. After choosing the second color where
specified, fill the remaining places independently.

Both colorings must fail on $U$, since they extend over $D$. But
the presence of the first color has changed at just one contact
of $U$, contradicting the single-contact lemma.

For instance, if the clique of $a,b$ is a triangle, $a$ and $b$
each have three low neighbors. Each has at most two in $D$ by
[the contact bound at a low with three high neighbors](../proofs/bk9-core/AgreementShared.lean).
Neither can have just one in $U$. So each has precisely one in $D$
and two in $U$. This leaves a real restriction on the two remaining
contacts. It does not yet exclude the configuration.
