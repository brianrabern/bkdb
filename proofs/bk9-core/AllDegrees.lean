import BorodinKostochka
import Hitting

/-!
# Borodin–Kostochka at every maximum degree at least nine

`BK9.borodin_kostochka`: for every `k ≥ 9`, a finite graph with all degrees at most `k` and no
`k`-clique has a proper colouring with `k - 1` colours.

The case `k = 9` is `BK9.borodin_kostochka_nine`.  The step from `k` to `k + 1` (`Bridge.step`)
removes a maximal independent set that meets every `k`-clique; such a set exists by the hitting
lemma `BK9.Hit.hitting`, which rests on `BK9.Transversal.independent_transversal`.
-/

namespace BK9

/-- The Borodin–Kostochka conjecture. -/
theorem borodin_kostochka (k : ℕ) (hk : 9 ≤ k)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ k) (hfree : G.CliqueFree k) : G.Colorable (k - 1) :=
  Bridge.all_of_nine (fun V _ _ G _ hd hf => borodin_kostochka_nine V G hd hf) k hk V G hdeg hfree

/-- In terms of the maximum degree and the chromatic number: if the maximum degree is at least 9
and the chromatic number is at least the maximum degree, there is a clique on that many vertices. -/
theorem clique_of_chromaticNumber_ge_maxDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 9 ≤ G.maxDegree)
    (hχ : (G.maxDegree : ℕ∞) ≤ G.chromaticNumber) : ∃ s, G.IsNClique G.maxDegree s := by
  by_contra h
  have free : G.CliqueFree G.maxDegree := fun s hs => h ⟨s, hs⟩
  have col := borodin_kostochka G.maxDegree hΔ V G (fun v => G.degree_le_maxDegree v) free
  have bound := col.chromaticNumber_le
  have h2 : G.maxDegree ≤ G.maxDegree - 1 := by exact_mod_cast hχ.trans bound
  omega

/-- The same conclusion from the hitting lemma as a hypothesis (kept for reference). -/
theorem borodin_kostochka_of_hitting (hit : ∀ k, 9 ≤ k → Bridge.Hitting k) (k : ℕ) (hk : 9 ≤ k)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ k) (hfree : G.CliqueFree k) : G.Colorable (k - 1) :=
  Bridge.bridge' borodin_kostochka_nine hit k hk V G hdeg hfree

/-- In a graph of maximum degree at most k+1, an independent set dominating the
degree-(k+1) vertices outside it is a full colour class in a k-colouring exactly
when it hits all k-cliques. In particular the domination hypothesis holds for
every maximal independent set. -/
theorem colour_class_iff (k : ℕ) (hk : 9 ≤ k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ k + 1)
    (J : Finset V) (hJ : ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v)
    (hdom : ∀ w, w ∉ J → G.degree w = k + 1 → ∃ u ∈ J, G.Adj w u) :
    (∃ C : G.Coloring (Option (Fin (k - 1))), ∀ v, C v = none ↔ v ∈ J) ↔
      ∀ Q : Finset V, G.IsNClique k Q → ∃ v ∈ Q, v ∈ J := by
  refine ⟨?_, Bridge.prescribed k (borodin_kostochka k hk) G hdeg J hJ hdom⟩
  rintro ⟨C, hC⟩ Q hQ
  have card : Fintype.card (Option (Fin (k - 1))) ≤ Q.card := by
    rw [Fintype.card_option, Fintype.card_fin, hQ.card_eq]
    omega
  obtain ⟨v, hv, e⟩ := C.surjOn_of_card_le_isClique hQ.isClique card
    (Set.mem_univ (none : Option (Fin (k - 1))))
  exact ⟨v, hv, (hC v).mp e⟩

/-- When there is no k-clique, any prescribed independent set can be made
monochromatic in a k-colouring. -/
theorem monochromatic_extension (k : ℕ) (hk : 9 ≤ k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ k + 1) (hfree : G.CliqueFree k)
    (I : Finset V) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    ∃ C : G.Coloring (Option (Fin (k - 1))), ∀ v ∈ I, C v = none := by
  obtain ⟨J, sub, ind, dom⟩ := Bridge.exists_maximal G I hI
  obtain ⟨C, hC⟩ := (colour_class_iff k hk G hdeg J ind (fun w hw _ => dom w hw)).mpr
    (fun Q hQ => (hfree Q hQ).elim)
  exact ⟨C, fun v hv => (hC v).mpr (sub hv)⟩

end BK9
