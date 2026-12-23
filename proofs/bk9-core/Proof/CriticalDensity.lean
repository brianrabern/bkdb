import DensityCloning
import Discharging

/-!
# A353 v2 III §4. The 5-critical density and equality theorem

The proof specializes Kostochka and Yancey, *A Brooks-type result for
sparse critical graphs*, arXiv:1408.0846, to k = 5 and the potential
p = 9|V| − 4|E|. No maximum degree hypothesis is required.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {S : Finset V}

theorem DensityMinimum.impossible (m : DensityMinimum G S) : False := by
  have := m.critical.discharging m.unique m.covered
  have := m.large
  omega

/-- Any subgraph-minimal obstruction to four-colourability is either 5-Ore
or has potential at most two. -/
theorem CriticalOn.density_bound (h : CriticalOn G S) : DensityBound G S := by
  by_contra no
  have fail : DensityFailure G S :=
    ⟨h,fun ore => no (.inl ore),by have : ¬ potential G S ≤ 2 := fun le => no (.inr le); omega⟩
  obtain ⟨_,_,_,m⟩ := fail.minimum
  exact m.impossible

theorem CriticalOn.non_ore_bound (h : CriticalOn G S) (non : ¬ FiveOreOn G S) :
    potential G S ≤ 2 := h.density_bound.resolve_left non

theorem CriticalOn.potential_le_five (h : CriticalOn G S) :
    potential G S ≤ 5 := h.density_bound.upper

theorem CriticalOn.ore_iff (h : CriticalOn G S) :
    FiveOreOn G S ↔ potential G S = 5 := by
  refine ⟨fun ore => ore.potential_five,fun eq => ?_⟩
  exact h.density_bound.resolve_right (by omega)

theorem CriticalOn.ore_of_three (h : CriticalOn G S) (high : 3 ≤ potential G S) :
    FiveOreOn G S := h.density_bound.resolve_right (by omega)

end BK9.V3
