import Layer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/-! Local counting for the random intermediate clique coloring in docs/WIDTH.md. -/
namespace Reopen
open Finset Function

/-- Unchanged positions of a possible rainbow. -/
noncomputable def kept (a : C → C) (k : ℕ) : Finset (Finset C) := by
  classical
  exact ((univ : Finset C).powersetCard k).filter fun (S : Finset C) => Set.InjOn a ↑S

def avoidsPair (i j : C) (k : ℕ) :=
  ((univ : Finset C).powersetCard k).filter fun S => i ∉ S ∨ j ∉ S

private theorem pairCounts : ∀ i j : C, i ≠ j →
    #(avoidsPair i j 3) = 2 ∧ #(avoidsPair i j 2) = 5 ∧
    #(avoidsPair i j 1) = 4 ∧ #(avoidsPair i j 0) = 1 := by decide

theorem keptCounts {a : C → C} (ha : ¬Injective a) :
    #(kept a 3) ≤ 2 ∧ #(kept a 2) ≤ 5 ∧ #(kept a 1) ≤ 4 ∧ #(kept a 0) ≤ 1 := by
  unfold Injective at ha
  push Not at ha
  obtain ⟨i,j,h,ne⟩ := ha
  have sub (k : ℕ) : #(kept a k) ≤ #(avoidsPair i j k) := by
    apply card_le_card
    intro S hs
    obtain ⟨m,inj⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨m, or_iff_not_imp_left.mpr fun hi hj =>
      ne (inj (not_not.mp hi) hj h)⟩
  obtain ⟨b,c,d,e⟩ := pairCounts i j ne
  exact ⟨(sub 3).trans_eq b, (sub 2).trans_eq c, (sub 1).trans_eq d, (sub 0).trans_eq e⟩

/-- With probability s of retaining each contact, the contribution
from j fresh contacts has the factor j! / 4^j. -/
theorem oneTenth {a : C → C} (ha : ¬Injective a) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : t = 1-s) :
    (#(kept a 3) : ℝ) * (s^3*t/4) + (#(kept a 2) : ℝ) * (s^2*t^2*2/16) +
    (#(kept a 1) : ℝ) * (s*t^3*6/64) + (#(kept a 0) : ℝ) * (t^4*24/256)
      ≤ 1/10 := by
  obtain ⟨b,c,d,e⟩ := keptCounts ha
  have hb : (#(kept a 3) : ℝ) ≤ 2 := by exact_mod_cast b
  have hc : (#(kept a 2) : ℝ) ≤ 5 := by exact_mod_cast c
  have hd : (#(kept a 1) : ℝ) ≤ 4 := by exact_mod_cast d
  have he : (#(kept a 0) : ℝ) ≤ 1 := by exact_mod_cast e
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hb ?_)
    (mul_le_mul_of_nonneg_right hc ?_)) (mul_le_mul_of_nonneg_right hd ?_))
    (mul_le_mul_of_nonneg_right he ?_)).trans ?_
  all_goals try positivity
  rw [h]
  linarith only [sq_nonneg (5*s^2-1)]

end Reopen
