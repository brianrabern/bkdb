# K6 at Δ = 9: the proof on one page

This is the main line as it stands in `lean/BK/Skeleton.lean`. The Lean name of each step is in brackets.
State on 20 December 2026: the main line is checked by Lean **from five lemmas that are still `sorry`**
(`sh lean/skeleton.sh` lists them). The theorem is proved when that list is empty.

**Theorem** [`k6_at_nine`]. A graph with maximum degree at most 9 that has no 8-colouring contains a K6.

**Proof.** Suppose not.

1. **Critical** [`critical`, proved]. Remove edges until every vertex matters: deleting any vertex that has
   a neighbour leaves an 8-colourable graph. The graph is still a counterexample.

2. **Run** [`Run`]. Split the vertices but one into three parts, two 3-colourable and one bipartite, with the
   bipartite part as large as possible and then as few edges inside parts as possible. The vertex left out sits in
   an *active component*: a K4 inside a 3-part or an odd cycle inside the bipartite part. A *move* takes a vertex
   of the active component to another part, where it creates the next active component. A *run* is a sequence of
   moves that follows fixed rules, each vertex moving at most once.

3. **Start** [`start`, sorry]. A run of length 0 exists.

4. **Progress** [`progress`, sorry]. If the active component has a vertex that has not moved, the run can be
   made one move longer.

5. **Supply** [`supply`, proved from three lemmas]. The active component always has a vertex that has not
   moved. If it did not, some K3 of a 3-part would have sent two of its own vertices into the same place, and
   that forces a K6. Three cases, by what the active component is:
   * a K4 of a 3-part [`no_exhaust_three`, sorry];
   * a triangle of the bipartite part [`no_exhaust_edge`, sorry; the witness case is proved];
   * a longer odd cycle of the bipartite part [`no_exhaust_path`, sorry].

6. **Runs of every length** [`step`, `runs`, proved]. By 3, 4 and 5.

7. **Too long** [`too_long`, proved]. Each vertex moves at most once, so a run has at most as many moves as
   there are vertices. This contradicts 6. ∎

## What is behind each `sorry`

| Lemma | What it contains | Where the hand argument is |
| --- | --- | --- |
| `start` | an optimal partition exists; Lemma 4 (K4 or odd cycle, whole component, the counts 3 + 4 + 2) | Cranston–Rabern §2; `research/swap/SIZE_FIRST.md` |
| `progress` | the rules name a move; the new partition is optimal; Lemma 4 again; a move is never blocked | `docs/LEMMA9_AUDIT.md` §5; `docs/K6_REDUCTION.md` §4, §5 |
| `no_exhaust_three` | Cranston–Rabern Lemma 9 with a bipartite partner allowed | `docs/LEMMA9_AUDIT.md` (Proposition L9) |
| `no_exhaust_edge` | the K2 lemma: witness case (done in Lean), the extremal cases | `docs/K2_HAND.md` |
| `no_exhaust_path` | Theorem T′; needs the rules for the bipartite part, which `Rules` does not state yet | `research/swap/hist/CANONICAL.md` |

## A correction

An earlier spoken sketch ended with "the run stops at a vertex that cannot move, and the components met along the
way give a clique of size 9 − 3". That is how Cranston and Rabern end their proof. It is not how this one ends: here
a vertex that has not moved can always move (step 4), so a run never stops, and the contradiction is step 7.
