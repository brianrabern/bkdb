import AllDegrees
import FractionalGap.Regular

/-! # The fractional and weighted gap bounds hold universally exactly at gap one

The positive direction uses ordinary BK. The negative direction uses only
the explicit graphs in FractionalGap.Examples.
-/
namespace BK9.WeightedGap
open Finset SimpleGraph

variable {D g : ℕ}

/-- Give every ordinary colour class coefficient one. -/
theorem cover_of_colorable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} (h : G.Colorable m) : Cover G m := by
  obtain ⟨C⟩ := h
  refine ⟨Fin m, inferInstance, fun i => univ.filter fun x => C x = i, fun _ => 1,
    ?_, by simp, by simp, ?_⟩
  · intro i x hx y hy _ adj
    simp only [Finset.mem_coe,mem_filter] at hx hy
    exact C.valid adj (hx.2.trans hy.2.symm)
  · intro v
    simp

/-- One of the ordinary colour classes carries at least the average weight. -/
theorem heavy_of_colorable {V : Type} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (pos : 0 < m) (h : G.Colorable m) (w : V → ℝ) :
    ∃ S : Finset V, G.IsIndepSet ↑S ∧ (∑ x, w x) ≤ m * ∑ x ∈ S, w x := by
  obtain ⟨C⟩ := h
  let X := fun i => univ.filter fun x => C x = i
  have nonempty : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,pos⟩,mem_univ _⟩
  have bound : (∑ _i : Fin m, ∑ x, w x) ≤ ∑ i : Fin m, (m : ℝ) * ∑ x ∈ X i, w x := by
    unfold X
    rw [← mul_sum, sum_fiberwise, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le nonempty bound
  refine ⟨X i,?_,hi⟩
  intro x hx y hy _ adj
  simp only [X,Finset.mem_coe,mem_filter] at hx hy
  exact C.valid adj (hx.2.trans hy.2.symm)

/-- Exact range for the putative fractional 5/6 theorem on arbitrary graphs. -/
theorem fractional_iff (hg : 1 ≤ g) (hd : 6*g+3 ≤ D) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ D) → G.CliqueFree (D-g+1) → Cover G (D-g : ℕ)) ↔ g = 1 := by
  constructor
  · intro all
    by_contra ne
    obtain ⟨_,deg,free,_,no,_⟩ := obstruction (by omega : 2 ≤ g) hd
    exact no (all _ (exampleGraph D g) deg free)
  · rintro rfl V _ _ G _ deg free
    rw [Nat.sub_add_cancel (show 1 ≤ D by omega)] at free
    exact cover_of_colorable (borodin_kostochka D (by omega) V G deg free)

/-- Exact range for nonnegative real vertex weights. -/
theorem weighted_iff (hg : 1 ≤ g) (hd : 6*g+3 ≤ D) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ D) → G.CliqueFree (D-g+1) →
      ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
        ∃ S : Finset V, G.IsIndepSet ↑S ∧
          (∑ x, w x) ≤ ((D-g : ℕ) : ℝ) * ∑ x ∈ S, w x) ↔ g = 1 := by
  constructor
  · intro all
    by_contra ne
    obtain ⟨_,deg,free,⟨w,_,bad⟩,_⟩ := obstruction (by omega : 2 ≤ g) hd
    obtain ⟨S,ind,good⟩ := all _ (exampleGraph D g) deg free (fun x => w x) (fun _ => by positivity)
    exact (bad S ind).not_ge (by exact_mod_cast good)
  · rintro rfl V _ _ G _ deg free w _
    rw [Nat.sub_add_cancel (show 1 ≤ D by omega)] at free
    exact heavy_of_colorable (by omega) (borodin_kostochka D (by omega) V G deg free) w


/-- For the ceiling formulation the first failing degree cap is 15.
Natural division (5D+8)/6 computes ⌈(5D+3)/6⌉. -/
theorem ceiling_iff (hd : 9 ≤ D) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ D) → Cover G (max G.cliqueNum ((5*D+8)/6) : ℕ)) ↔ D ≤ 14 := by
  constructor
  · intro all
    by_contra big
    let g := (D-3)/6
    have hg : 2 ≤ g := by unfold g; omega
    have cap : 6*g+3 ≤ D := by unfold g; omega
    have eq : (5*D+8)/6 = D-g := by unfold g; omega
    obtain ⟨_,deg,free,_,no,_⟩ := obstruction hg cap
    have small : (exampleGraph D g).cliqueNum ≤ D-g := by
      obtain ⟨S,hs⟩ := (exampleGraph D g).exists_isNClique_cliqueNum
      by_contra high
      exact (free.mono (show D-g+1 ≤ (exampleGraph D g).cliqueNum by omega)) S hs
    have cov := all _ (exampleGraph D g) deg
    rw [eq,max_eq_right small] at cov
    exact no cov
  · intro upper V _ _ G _ deg
    let k := max G.cliqueNum ((5*D+8)/6)
    have kd : D ≤ k+1 := by unfold k; omega
    have free : G.CliqueFree (k+1) := by
      intro S hs
      have := hs.isClique.card_le_cliqueNum
      rw [hs.card_eq] at this
      unfold k at this
      omega
    exact cover_of_colorable (borodin_kostochka (k+1) (hd.trans kd) V G
      (fun v => (deg v).trans kd) free)

end BK9.WeightedGap
