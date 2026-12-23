# A cut proof of no return at an Ore witness

Hongyang Wang's [A proof of the Borodin–Kostochka conjecture, v1](https://arxiv.org/abs/2612.33470v1)
claims full BK. [Theorem 7.7](https://arxiv.org/pdf/2612.33470v1#page=31)
gives a structural alternative to choosing which terminal pairs to block.
The reverse trial, the choice of the departing high and the minimization
over future moves are Wang's. Here is a variant of the middle of his proof.
It uses a diamond for the reverse trial and a single cut for all the
larger Ore graphs.

## What is needed from the partition

Use Wang's full states in the family of Theorem 5.5 and act on side X.
A witness is a 5-critical subgraph of X. Write W for the subgraph of
ordinary vertices on X. We use the following facts from the paper.

* Witnesses lie in W. In a witness, a releasable vertex has degree five
  in W, a fixed (ordinary nonreleasable) vertex has degree four in W.
  Hence every high is releasable, and a fixed witness vertex uses every
  ordinary contact (Lemma 3.3).
* Releasables have a four-clique as opposite neighbourhood, called their
  support. Adjacent releasables share a support. Those sharing a support
  with a witness high are in that witness and form a clique with it
  (Theorem 5.5 and Lemma 3.11).
* A move substitutes a releasable y for a witness high x, leaving the
  other ordinary vertices and their releasability unchanged. Groups of
  releasables with a common support persist, with y taking x's place.
  The opposite support replaces y by x (Lemma 7.4 and §7.4).

Let J be an Ore witness. Take Wang's move x → y from Lemma 7.6.
The high x shares a low triangle T with a nonadjacent high c in J.
The entrant y misses some t in T by exposure of x. There is a second
releasable b in the group of x. It belongs to J and sees x.

Stop just before the first subsequent move from this group or from
a vertex of J − x. All vertices of J − x are still ordinary with their
original status. The reverse substitution y → x is available as a
**trial** by Wang's Lemma 5.6, as in his Theorem 7.7. It need not be a
move. In particular y need not belong to any witness.

## The diamond

Every vertex of T is fixed. Otherwise it would force x and c into the
same group before the move. Thus any current witness K meeting T must
contain T and c, using all their edges from T.

Here is a direct proof that this is impossible, in place of invoking the
general Lemma 7.2. In K the vertex t is low. Hence K minus t and y is
connected by Lemma 3.10, since a separating pair must consist of highs.
If y is absent use 2-connectivity. All four K-neighbours of t survive
because y misses t.

Perform the trial for comparison and call the resulting side Z.
In Z − t those four neighbours lie in one component with x. It contains
the diamond on the other two triangle vertices, x and c. In a tree of
four-cliques joined by bridges every triangle lies in a block, so two
triangles sharing an edge lie in one clique. The diamond is induced
since x misses c. Thus this component is not a tree of four-cliques.

Deleting t from Z therefore produces at most d_Z(t) − 5 new components
of the counted kind. Five neighbours are already in the diamond's
component. By Wang's formula α = e + (number of such components) the
marginal of t is at least five. It is exactly five by primary minimality.
Now t and x are adjacent releasables in the trial state, so have equal
supports. This would make t adjacent to y, a contradiction.

Consequently K misses T. It also misses c, which still has three ordinary
neighbours in T and would have ordinary degree only five in K's state.

## The cut

Here is the useful general inequality. Put A = V(J) − {x} and
S = A ∩ V(K). Let L be the releasable lows of J. Then

    e_K(S, V(K) − S) ≤ |S ∩ L| + |N_J(x) ∩ S|.

Indeed all old J-neighbours of v in A still count towards its ordinary
degree, even those outside K. If v belongs to S, its ordinary degree is
at most its old J-degree plus one for membership in L. Only the old
edge to x can free one more place. Sum over S.

Two immediate consequences of the [split description](SEVEN_STATIC_GRAPHS.md)
or Wang's Lemma 6.3 give the bounds we need.

* Above order nine at most one low is releasable. Its high neighbours
  must be exactly one whole high component. Triangle vertices see two
  nonadjacent highs. With two split roots only a remaining root seeing
  both ends of the high edge qualifies, and there is at most one.
  With three split roots the remaining roots each see three highs,
  never a whole component by itself. In the split inside a triangle
  every low sees only part of some high edge.
* At order nine the remaining four-clique splits into the pair seeing x
  and the pair seeing c. The former contains b. Thus the latter are
  fixed, since either if releasable would put b and c in the same group.

In particular J is induced. An extra edge needs two releasable lows,
and at nine those lie in a clique.

Above order nine, the cut is at most **one plus two**, since x has only
two neighbours off T. If S is nonempty it is proper in K, as J − x is
4-colourable and induced. This contradicts 4-edge-connectivity of K.
Indeed, across at most three edges a random permutation of four colours
on one shore has fewer than one expected clash.

At nine the fixed pair seeing c cannot belong to K once c is absent.
Only the pair seeing x remains in A as possible members of K. Each has
at most one neighbour in S and at most two outside A by the same degree
count, short of four.

This pinpoints one use of b. Without it, both lows seeing c could pass
the local release tests together. On the remaining four-clique the two
lows seeing x would each lose x, and the two seeing c would each have
one unit of slack. This allows four outgoing edges by the count alone.
It does not construct an actual return.

Thus **every current witness misses all of J − x**. This prevents the
proposed first move, since a move from the group would require a witness
containing b. Minimizing the number of groups usable in any finite
continuation now excludes Ore witnesses, exactly as in Wang's §7.6.

## Scope and check

The side excludes K₅, so the relevant list consists of the seven
*noncomplete* clustered Ore types. The seven *static* graphs in this
repository include K₅ and omit one order-17 type. Wang's form 4 covers
both order-17 matching types.

This proof still assumes Wang's preparation, especially the separation
by a matching in §5, the elimination of isolated copies in §6, and
persistence and move existence in §7. It does not replace his general
trial lemma for §8. To use this in [our H–J argument](TWO_PASSES.md)
one must supply these hypotheses before contracting protected triangles.
The exchange rule for moving highs alone does not supply a reverse trial.

Run `python3 research/check_wang_cut.py` for the finite shape checks.
The script generates the seven types and tests the bounds for all
choices of releasable lows and oriented terminals passing the stated
necessary tests, including the presence of b. There are 6, 8 and 15
tests at orders 9, 13 and 17. A separate check at nine drops the
condition on b and recovers the four available edges above. The script
does not check the partition lemmas or certify the preprint.
