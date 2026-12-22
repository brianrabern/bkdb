import InactiveMaximum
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

theorem all_witnesses :
    (∀ (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V),
      Witness G (k.state.H \ D) J W → Descent G J k.state D W) ∧
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj) (W : Finset V),
      Descent G J k.state D W ∧ ∀ ⦃u v⦄, J.Adj u v → u ∈ W ∧ v ∈ W := by
  classical
  obtain ⟨J,W,w,edges⟩ := (j.all _ j.path).witness
  exact ⟨fun _ _ _ => j.witness_descent m,J,_,W,j.witness_descent m w,edges⟩

theorem along_turns (path : ReflTransGen (MovingTurn G p D l) k n)
    (w : Witness G (n.state.H \ D) J W) :
    Descent G J n.state D W ∧
      ∃ (tri : V → Finset V) (mate : V → V) (K : SimpleGraph V)
        (_ : DecidableRel K.Adj) (R : Finset V),
        ProtectedReduction J W (protectedFours k.state J W) tri mate K R ∧
        WitnessGroups G J p n.state D W (typeURows G J n.state W) tri ∧
        W.card = R.card + 4 * (protectedFours k.state J W).card :=
  j.restricted_descent m path w ((j.moving_walk m path).1.witness_ore m w)

end Joint
end BK9.V3.Partition
