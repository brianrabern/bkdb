import InactiveSeven
import ThreeTipsCap
import StaticColour

/-! XII §§3–4. Exclude the static reduction and descend on the original
critical witness at every joint maximum. -/
namespace BK9.V3.Inactive
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S U : Finset V} {P : Finset (Finset V)} {T : V → Finset V}
    {B : Finset V → Finset V} {C : V → Finset V}

theorem Data.ore (d : Data G S P U T) (th : Threes G S P U T B C) : FiveOreOn G S :=
  d.ore_of_static th (fun _ _ _ _ h => Static.impossible h)

end BK9.V3.Inactive

namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

open Relation
variable {l k n : Lift V}

namespace Joint
variable (j : Joint G p D l k) (m : Reverse.Minimum G)
include j m

theorem witness_ore (w : Witness G (k.state.H \ D) J W) : FiveOreOn J W := by
  obtain ⟨_,d,th⟩ := j.inactive_inputs m w
  exact d.ore th

theorem witness_descent (w : Witness G (k.state.H \ D) J W) :
    Descent G J k.state D W :=
  j.low_splits_of_ore m w (j.witness_ore m w)


end Joint
end BK9.V3.Partition
