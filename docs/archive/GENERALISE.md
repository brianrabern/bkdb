# After K6 at Δ = 9: what generalises, and what stands between this and Borodin–Kostochka

Written 20 December 2026. **Nothing in this note is proved.** It is a plan: counts that can be checked on
one line are marked (count); everything else is a judgement. The K6 theorem itself is not yet proved in Lean
(`research/club-k6-lean/PROGRESS.md`: five `sorry`).

## 1. Why Δ = 9 has a short ending

A Mozhan partition for Δ has parts with r_1 + … + r_k = Δ − 1. A vertex that can be the left-out one has at
least r_j neighbours in every part j, so **it has exactly one unit of slack** (count): either one part holds
r_j + 1 of its neighbours, or its degree is Δ − 1.

When an active K_{r_a + 1} sends a vertex to a part b and the two components are joined, the clique found is
(K_{r_a+1} minus the mover) ∨ K_{r_b}, of size r_a + r_b. With **three** parts that is Δ − 1 − r_c. At Δ = 9
with (3,3,2), a joined pair of 3-part components is already a K6 = K_{Δ−3}. So "no K6" forbids every such
join outright, the walk never stops for that reason, and the contradiction is a count (each vertex moves
once). With four or more parts a joined pair is far below Δ − 3 and is not a contradiction; one then needs
Cranston and Rabern's ending (a stuck vertex, clubs pairwise joined in all parts but one, clique of size
Δ − r_c). **The infinite-walk ending is special to three parts.**

The one join that is not immediate at Δ = 9 is 3-part → bipartite part: (K4 minus the mover) ∨ K2 is only a
K5. That is exactly where the new work was (two sends from one club, a witness, the whole K4 joined to the
K2).

## 2. The open cases of Cranston–Rabern's Conjecture 1 are the cases that need bipartite parts

Their Theorem 3 uses parts of size 3 and 4 and gets K_{Δ−3} when Δ ≡ 1 (mod 3) (all parts 3) and K_{Δ−4}
otherwise (a 4-part may be the one dropped). Their Conjecture 1 (K_{Δ−3} whenever χ ≥ Δ) is open for
Δ ∈ {6, 8, 9, 11, 12}. Allow parts of size 2 and write Δ − 1 with 3s and as few 2s as possible (count):

| Δ | Δ − 1 | parts | bipartite parts | parts in all |
| --- | --- | --- | --- | --- |
| 6 | 5 | 3, 2 | 1 | 2 |
| 9 | 8 | 3, 3, 2 | 1 | 3 |
| 12 | 11 | 3, 3, 3, 2 | 1 | 4 |
| 8 | 7 | 3, 2, 2 | 2 | 3 |
| 11 | 10 | 3, 3, 2, 2 | 2 | 4 |

So **Δ ≡ 0 (mod 3) needs one bipartite part and Δ ≡ 2 (mod 3) needs two**, and in each case the largest part
is 3, so the Cranston–Rabern ending would give Δ − 3. The statement to aim at:

> **Target (bipartite-part Mozhan theorem).** Let Δ − 1 = r_1 + … + r_k with every r_i ∈ {2, 3}. If
> χ(G) ≥ Δ(G) = Δ then ω(G) ≥ Δ − 3.

It would settle all five open cases. Known example consistent with it: C5[K3] has χ = Δ = 8 and ω = 6.

What each case needs beyond Δ = 9:

* **Δ = 8, (3, 2, 2). The nearest relative.** Three parts again, so a joined pair is decisive: 3-part ↔
  bipartite part gives (K4 − x) ∨ K2 = K5 = K_{Δ−3} at once (the role 3 ↔ 3 plays at Δ = 9). The pair
  bipartite ↔ bipartite gives only K2 ∨ K2 = K4 and needs a witness argument (the role 3 → bipartite plays
  at Δ = 9). New: odd cycles in two parts, and moves cycle → cycle. A vertex on a cycle has 6 further
  neighbours with lower bounds 3 and 2, slack 1, so it can always move (count).
* **Δ = 12, (3, 3, 3, 2).** An unmoved vertex of a K4 always has another 3-part with exactly three
  neighbours (count: slack 1, two other 3-parts). So the bipartite part is entered only when the moves to
  3-parts are all to joined clubs. The 3-part moves are Cranston and Rabern's own setting; a joined pair is
  only a K6, so their ending is needed, and it must be extended to a stuck vertex whose remaining move is
  into the bipartite part. Our path-club tools are needed there, in a form that does not use "the other
  3-part is unique".
* **Δ = 11, (3, 3, 2, 2).** Both difficulties.
* **Δ = 6, (3, 2).** Two parts. A vertex on an active cycle can have all four further neighbours in the
  3-part and then cannot move at all (count). A different argument is needed; the target is only a triangle.

What in the present proof is specific to (3,3,2) and would have to be restated: the ledgers of
`docs/archive/K2_HAND.md` (the nine neighbours of a vertex with profile (3,4,2) are named one by one); S3F as "the
other 3-part"; Lemma R's alternation of origin parts (two 3-parts). What is not specific: Lemma 6(a) and
Pairing (pure colouring), the exchange lemmas, Lemma 4 for r = 2, the Parity Lemma, canonical exit.

## 3. The ceiling of the method at Δ = 9

The Cranston–Rabern ending gives a clique of size Δ − r_c, where c is the part in which the stuck vertex has
its extra neighbour. With (3,3,2) that is K6 if c is a 3-part and **K7 if c is the bipartite part**
(K4 ∨ K3 across the two 3-parts). No partition argument of this kind gives more than Δ − 2: the part with the
extra neighbour is always lost. **K9 is out of reach of Mozhan partitions alone.**

K7 at Δ = 9 would be a new theorem beyond Conjecture 1. It is harder than K6 in a precise way: under ω ≤ 6
the K6s that our lemmas produce (K4 ∨ K2, K3 ∨ K3) are no longer contradictions, so clubs can be exhausted
and the walk stops. One would have to show that it stops only at a K4 joined to a K3 of the other 3-part.

## 4. From K6 to Borodin–Kostochka

Facts from the literature (see `docs/LITERATURE.md`; taken from abstracts and search extracts):

* Kostochka–Catlin: a counterexample at some Δ ≥ 10 gives one at Δ − 1. So **Δ = 9 is the whole conjecture.**
* Cranston–Rabern (arXiv 1203.5380): Borodin–Kostochka is equivalent to "every graph with χ ≥ Δ = 9 contains
  K3 ∨ E6 as a subgraph": **a triangle with six common neighbours.**
* Large Δ: Reed (10^14); Liu–Sun–Wang–Zeng, arXiv 2603.16670 (5.3 × 10^6); a preprint of late 2026,
  arXiv 2611.05423, claims Δ ≥ 750 (computer-assisted, not refereed).

A ladder in the terms of the equivalence. Let τ(G) be the largest number of common neighbours of a triangle.

| Statement for every G with χ ≥ Δ = 9 | Status |
| --- | --- |
| τ ≥ 2 (from K5) | known |
| τ ≥ 3 (from K6) | this programme |
| τ ≥ 4 (from K7, or directly) | open; the first rung beyond |
| τ ≥ 6 | Borodin–Kostochka |

Where common neighbours of a triangle come from in a walk: every K4 of a 3-part is a triangle plus a common
neighbour, successive K4s of one club share triangles, and every join adds common neighbours. In the witness
lemma the triangle {n, g, r} has the common neighbours e, w (the two K4s) and v (the K2 partner): three.

Honest assessment of the routes:

1. **τ ≥ 4 directly.** Run the walk without assuming ω ≤ 5, to the first exhaustion. The proof of K6 then
   gives a K6 in a known position relative to the partition (which part each vertex is in, which have
   moved). Ask for one more vertex adjacent to a triangle of it; candidates are the next arrival at the
   sending club and the fourth member of the first K4. This is a finite question about the configurations at
   the end of `docs/archive/K2_HAND.md` and could be tested by the existing engine before any proof is tried.
   Smallest step that is new.
2. **K7.** As in §3. Needs an idea for exhausted clubs.
3. **K6 inside mule theory.** A minimum counterexample at Δ = 9 now contains a K6. Cranston and Rabern's
   classification of d1-choosable joins restricts what surrounds a clique (for t ≥ 6, the common
   neighbourhood B of a K_t must have ω(B) ≥ |B| − 1). By itself this gives little, because a K6 in a graph
   with Δ = 9 has few common neighbours anyway. It becomes useful only with a statement about *where* the K6
   is, which route 1 would supply.
4. **Full Borodin–Kostochka.** No route is known. The partition method loses one part by its nature (§3);
   the equivalence asks for near-twins around a triangle, which is K9 in all but name. Any honest plan puts
   several new ideas between here and there.

## 5. Order of work proposed

1. Finish the Lean proof of K6 at Δ = 9 (`research/club-k6-lean/PROGRESS.md`).
2. State Lemma 4, the Parity Lemma and canonical exit for a general partition with parts in {2, 3}, and see
   which hypotheses they really use. This is cheap and decides whether §2 is one theorem or five.
3. Δ = 8 with (3, 2, 2): the nearest case, three parts, same ending.
4. Route 1 of §4 by computation, then by hand.
5. Δ = 12 with the Cranston–Rabern ending.
