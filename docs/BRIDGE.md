# From maximum degree 9 to every maximum degree at least 9

22 December 2026. Status: **the reduction is in Lean; one published lemma is a hypothesis.**

## 1. What is proved in Lean

`proofs/bk9-core/Bridge.lean` (Mathlib only) and `proofs/bk9-core/AllDegrees.lean`:

    def BKat (k : ℕ) : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ k) → G.CliqueFree k → G.Colorable (k - 1)

    def Hitting (k : ℕ) : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ k + 1) → G.CliqueFree (k + 1) →
      ∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ ∀ Q : Finset V, G.IsNClique k Q → ∃ v ∈ Q, v ∈ I

    theorem step (k : ℕ) (hk : 1 ≤ k) (h : BKat k) (hit : Hitting k) : BKat (k + 1)
    theorem bridge (h9 : BKat 9) (hit : ∀ k, 9 ≤ k → Hitting k) : ∀ k, 9 ≤ k → BKat k
    theorem BK9.borodin_kostochka_of_hitting (hit : ∀ k, 9 ≤ k → Bridge.Hitting k) (k : ℕ) (hk : 9 ≤ k) … :
      G.Colorable (k - 1)

Proof of `step`: take an independent set I meeting every k-clique, enlarge it to a maximal independent set
J, delete J. Every remaining vertex lost a neighbour, so degrees are at most k; no k-clique remains. Colour
the rest with k − 1 colours and give J one new colour.

Check: Konigsberg run 51220603308 (`Bridge.lean` alone) and run 51222243521 (the whole of `proofs/bk9-core`
at bkdb `0824483`, with the composition with `BK9.borodin_kostochka_nine`): standard axioms only.

## 2. The hypothesis, and where it is proved in the literature

`Hitting k`: a graph with all degrees at most k + 1 and no (k + 1)-clique has an independent set meeting
every k-clique.

* It is a special case of **L. Rabern, On hitting all maximum cliques with an independent set, J. Graph
  Theory 66 (2011) 32–37 (arXiv 0907.3705)**: a graph with ω ≥ (3/4)(Δ + 1) has an independent set I with
  ω(G − I) < ω(G). Here ω = k and Δ ≤ k + 1, and k ≥ (3/4)(k + 2) holds from k = 6 on. (If the graph has
  no k-clique, take I empty.)
* A. King later relaxed the condition to ω > (2/3)(Δ + 1) (arXiv 0911.1741).
* The reduction of the conjecture to maximum degree 9 is credited to **Kostochka** and, independently,
  **Catlin**; see Cranston and Rabern, arXiv 1203.5380, Lemmas 1.5 to 1.9, where the argument by hitting sets
  is written out. (From memory, to be checked against their reference list: P. Catlin, PhD thesis, Ohio
  State University, 1976; A. V. Kostochka, Metody Diskret. Analiz. 35 (1980) 45–70.)

So the conjecture for all maximum degrees at least 9 now rests on: the Lean proof at degree 9, the Lean
reduction above, and this one cited lemma. Under the rule of 20 December the general statement is **not yet
"proved"**; it is Lean modulo one published lemma.

## 3. What it would take to remove the hypothesis (argued, not in Lean)

Let all degrees be at most k + 1, no (k + 1)-clique, k ≥ 9.

1. Two different k-cliques that meet share at least k − 2 vertices (a common vertex sees their union, so the
   union has at most k + 2 vertices). Hence "meeting" is an equivalence relation on k-cliques.
2. Fix a class, a clique Q0 in it and the union U of the class. A vertex of U outside Q0 has at least k − 2
   neighbours in Q0, and a vertex of Q0 has at most 2 neighbours outside Q0, so |U − Q0| ≤ 2.
3. The *core* of the class: the vertices of Q0 adjacent to all of U − Q0. It has at least k − 4 vertices, and
   it lies in every clique of the class (a core vertex outside a clique Q' of the class would extend Q' to a
   (k + 1)-clique). A core vertex sees all of U, so it has at most 2 neighbours outside U.
4. Unions of different classes are disjoint. So we need one vertex from each core, pairwise non-adjacent,
   where every core has at least 5 vertices and every core vertex has at most 2 neighbours in other cores.
   Haxell's theorem on independent transversals (parts of size at least twice the maximum degree) gives it.

Steps 1 to 3 are routine to formalise. Step 4 needs Haxell's theorem for maximum degree 2, which is the real
work; we found no shortcut that avoids it.
