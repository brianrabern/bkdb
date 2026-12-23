# K6 at Δ = 9: the proof on one page

This is the main line as it stands in `research/club-k6-lean/BK/Skeleton.lean`. The Lean name of each step is in brackets.
State on 20 December 2026 (evening): the main line is checked by Lean **from five lemmas that are still `sorry`**
(`sh research/club-k6-lean/skeleton.sh` lists them). The theorem is proved when that list is empty.

**Theorem** [`k6_at_nine`]. A graph with maximum degree at most 9 that has no 8-colouring contains a K6.

**Proof.** Suppose not.

1. **Critical** [`critical`, proved]. Remove edges until every vertex matters: deleting any vertex that has
   a neighbour leaves an 8-colourable graph. The graph is still a counterexample.

2. **Partition** [`partition`, **proved**; `Partition.lean`]. Split the vertices but one into three parts, two 3-colourable and one
   bipartite, *optimally*: the bipartite part as large as possible, then as few edges inside parts as possible.
   The vertex left out has at least 3, 3, 2 neighbours in the parts and at most 9 in all, so it can be put in a
   3-part where it has at most three. Its component there is the *active component*.

3. **Structure** [`structure_lemma`, sorry]. In an optimal partition the active component is a K4 of a 3-part
   or an odd cycle of the bipartite part, and it is a whole component. Any of its vertices can be the one left
   out. An active vertex has at most four neighbours in another 3-part.

4. **Shuffle** [`shuffle`, proved from two lemmas]. A vertex of the active component that has not moved can
   move to another part where it just fails to fit, and the partition is again optimal. Which vertex moves,
   and where, is fixed by rules. A *walk* is a sequence of such moves in which each vertex moves at most once.
   * a walk and one more legal move give a longer walk [`Walk.extend`, **proved**];
   * the rules always name a legal move [`move_exists`, sorry].

5. **Supply** [`supply`, proved from three lemmas]. The active component of a walk always has a vertex that has
   not moved. If it did not, some K3 of a 3-part would have sent two of its own vertices into the same place, and
   that forces a K6. Three cases, by what the active component is:
   * a K4 of a 3-part [`no_exhaust_three`, sorry];
   * a triangle of the bipartite part [`no_exhaust_edge`, sorry; the witness case is proved];
   * a longer odd cycle of the bipartite part [`no_exhaust_path`, sorry].

6. **Walks of every length** [`step`, `walks`, proved]. By 2, 3, 4 and 5.

7. **Too long** [`too_long`, proved]. Each vertex moves at most once, so a walk has at most as many moves as
   there are vertices. This contradicts 6. ∎

## The rules [`Rules`]

1. From a K4 of a 3-part: if a vertex that has not moved has exactly three neighbours in the other 3-part, one
   such vertex moves there (S3F).
2. Otherwise a vertex moves into the bipartite part. An entry that does not use up its target is chosen if there
   is one, and among those a single edge before a longer path.
3. From a cycle of the bipartite part: a neighbour of the vertex that entered last leaves, if one of them has
   not moved (canonical exit).
4. At a long cycle that has just been entered for the first time: the neighbour leaves whose new club is not
   completely joined to the entrant, if there is one (rule C′).

## What is behind each `sorry`

| Lemma | What it contains | Where the hand argument is |
| --- | --- | --- |
| `structure_lemma` | Lemma 4 (needs Brooks' theorem for Δ ≤ 3), the virtual move, the profile (3,4,2) | Cranston–Rabern §2; `research/swap/SIZE_FIRST.md`; `research/club-k6-lean/BK/Exchange.lean` has the exchange step |
| `move_exists` | the rules always name a move (degree 9 = 3 + 4 + 2); the exchange keeps the partition optimal | `docs/archive/LEMMA9_AUDIT.md` §5; `research/club-k6-lean/BK/Exchange.lean` (`exch0_isMin`, …) |
| `no_exhaust_three` | Cranston–Rabern Lemma 9 with a bipartite partner allowed | `docs/archive/LEMMA9_AUDIT.md` (Proposition L9) |
| `no_exhaust_edge` | the K2 lemma: witness case (done in Lean), the extremal cases | `docs/archive/K2_HAND.md` |
| `no_exhaust_path` | Theorem T′ | `research/swap/hist/CANONICAL.md` |

## Is this the proof from the Book? Measured against Landon Rabern's own proofs

Nobody can say what he would have approved. What can be checked is the shape of his proofs
(the partition theorem of arXiv 1202.5855; Cranston–Rabern, arXiv 1305.3526, §2) against this one.

**The same shape.**
* An extremal partition, with the potential stated at the start.
* One lemma for the local structure (their Lemma 4), proved once.
* One lemma for the move (the "vertex shuffle"): it keeps the partition optimal.
* The contradiction is a count: a sequence in which each vertex moves once cannot go on.
* Colouring facts are kept apart from facts that need the extremal choice.

**Where it falls short of that standard.**
* **Four rules.** Their sequence needs "each vertex moves once" and "consecutive active components are not joined".
  This one needs four rules for choosing the move, and rule C′ exists to close one case. This is the least
  Book-like part.
* **Three exhaustion lemmas.** Their Lemma 9 is one counting lemma for every club. Here the three kinds of club
  have three proofs of one shape (two mates, a witness, an extremal case), and no single argument for the
  extremal case was found (`docs/archive/SENDER.md` §7).
* **The potential.** Size first, then edges. It is not his potential; it is what makes the bipartite part work.
* **Δ = 9 only.** His statements are for all Δ, or for all part sizes r. Nothing here is.

## A correction

An earlier spoken sketch ended with "the run stops at a vertex that cannot move, and the components met along the
way give a clique of size 9 − 3". That is how Cranston and Rabern end their proof. It is not how this one ends: here
a vertex that has not moved can always move (step 4), so a walk never stops, and the contradiction is step 7.
