# From maximum degree 9 to every maximum degree at least 9

22 December 2026, 18:55 PST. Status: **in Lean, with no hypothesis.**

## 1. The theorems

`proofs/bk9-core`, files `Bridge.lean`, `Transversal.lean`, `Hitting.lean` (Mathlib only) and `AllDegrees.lean`:

    theorem BK9.borodin_kostochka (k : ℕ) (hk : 9 ≤ k)
        (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (hdeg : ∀ v, G.degree v ≤ k) (hfree : G.CliqueFree k) : G.Colorable (k - 1)

    theorem BK9.clique_of_chromaticNumber_ge_maxDegree … (hΔ : 9 ≤ G.maxDegree)
        (hχ : (G.maxDegree : ℕ∞) ≤ G.chromaticNumber) : ∃ s, G.IsNClique G.maxDegree s

Check: Konigsberg run 51231271713 on bkdb `c8d4eef` (whole package built; audit prints only `propext`,
`Classical.choice`, `Quot.sound` for both, and for `BK9.Hit.hitting` and
`BK9.Transversal.independent_transversal`). The three new files alone: run 51230786883.

The case k = 9 is Chris's `BK9.borodin_kostochka_nine`. Everything on this page is the step from k to k + 1.

## 2. The step (`Bridge.step`)

Let all degrees be at most k + 1 with no (k + 1)-clique. Take an independent set I meeting every k-clique
(the hitting lemma), enlarge it to a maximal independent set J, delete J. Every remaining vertex lost a
neighbour, so degrees are at most k; no k-clique remains. Colour the rest with k − 1 colours by the case k and
give J one new colour.

## 3. The hitting lemma (`Hit.hitting`), k ≥ 9

*A graph with all degrees at most k + 1 and no (k + 1)-clique has an independent set meeting every k-clique.*

This is the case needed of Rabern's lemma (J. Graph Theory 66 (2011) 32–37; dissertation §4.1), which goes
back to Kostochka's reduction. The published proofs use Haxell's theorem on independent transversals. The
proof formalised here does not.

1. A vertex of a k-clique has at most two neighbours outside it. (`outside_le_two`)
2. Take a largest family F of pairwise disjoint k-cliques. Every k-clique meets a member of F.
3. For D in F let X be the set of vertices outside D that lie in a k-clique meeting D. Then |X| ≤ 2: three
   such vertices would have a common neighbour in D, which would then have three neighbours outside D.
   (`ext_le_two`)
4. The *core* of D is the set of vertices of D adjacent to all of X. It lies in every k-clique meeting D,
   since otherwise that clique could be enlarged. (`core_subset`)
5. The core has at least 8 vertices, or its vertices have no neighbours outside D ∪ X and hence none in
   another member of F. (`core_big_or_closed`, `ext_not_mem`) The three cases are |X| = 0, 1, 2 with cores of
   size at least k, k − 1, k − 4.
6. Choose one vertex in every core of the first kind, pairwise non-adjacent, by the lemma below; choose any
   vertex in the other cores. The chosen vertices are independent and every k-clique contains one.

## 4. The transversal lemma (`Transversal.independent_transversal`)

*Let R be a symmetric irreflexive relation in which every element has at most two partners, and let some
parts each have at least 8 elements. Then one element can be chosen from each of these parts with no two
chosen elements related.*

Proof. The pairs of R split into three matchings: colour the pairs greedily, a pair meets at most two others
(`edge_color`). For one matching, every finite set S has a subset S′ with no matched pair that keeps at
least half of every part, rounded down (`halve`): pair up the elements inside each part; choose an element,
exclude its partner in the matching, choose the pair-mate of that partner, exclude *its* partner, and so on.
Each excluded element is paid for by its chosen pair-mate, so every part keeps one of every two. Three
halvings take 8 to 4 to 2 to 1. ∎

In general the same argument gives: if the conflicts are a union of q matchings and every part has at least
2^q elements, an independent transversal exists. This is weaker than Haxell's bound but needs only induction.

## 5. Credit

The reduction to maximum degree 9 is due to Kostochka and, independently, Catlin (see Cranston and Rabern,
arXiv 1203.5380, Lemmas 1.5 to 1.9). The hitting lemma in the form with ω ≥ (3/4)(Δ + 1) is Rabern's; King
relaxed it to ω > (2/3)(Δ + 1) (arXiv 0911.1741).
