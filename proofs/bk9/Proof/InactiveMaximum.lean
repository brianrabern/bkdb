import InactiveSeven
import ThreeTipsCap

/-! XII §3 on the actual witness after all estimates of VIII. -/
namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

variable {l k : Lift V}

namespace Joint
variable (j : Joint G p D l k) (m : Reverse.Minimum G)
include j m

theorem inactive_displays (w : Witness G (k.state.H \ D) J W) :
    let U := typeURows G J k.state W
    let P := activeGroups G J k.state.B W U
    ∃ T Y, Inactive.Displays J W P U T Y := by
  obtain ⟨T,d,_⟩ := j.inactive_inputs m w
  exact ⟨T,d.displays⟩

theorem static_of_nonOre (w : Witness G (k.state.H \ D) J W) (n : ¬FiveOreOn J W) :
    let U := typeURows G J k.state W
    let P := activeGroups G J k.state.B W U
    ∃ T Y X, ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj),
      Inactive.Final J W P U T Y K X ∧ Static K X (Inactive.retained P K X) := by
  obtain ⟨T,d,th⟩ := j.inactive_inputs m w
  exact ⟨T,d.static_of_nonOre th n⟩

theorem ore_of_exclusion (w : Witness G (k.state.H \ D) J W)
    (exclude : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (X : Finset V)
      (P : Finset (Finset V)), Static K X P → False) :
    FiveOreOn J W := by
  by_contra n
  obtain ⟨_,_,X,K,dec,_,h⟩ := j.static_of_nonOre m w n
  exact exclude K X _ h

theorem splits_of_exclusion (w : Witness G (k.state.H \ D) J W)
    (exclude : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (X : Finset V)
      (P : Finset (Finset V)), Static K X P → False) :
    Descent G J k.state D W :=
  j.low_splits_of_ore m w (j.ore_of_exclusion m w exclude)

end Joint
end BK9.V3.Partition
