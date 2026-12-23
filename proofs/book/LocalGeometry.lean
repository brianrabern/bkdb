import HighFork

/-! # Only Ore witnesses at sinks remain -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

theorem nonOre_shape (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (j : Witness G (s b) J W)
    (non : ¬ FiveOreOn J W) : Nonempty (P.LocalShape G s b J W) := by
  obtain ⟨F,dec,f⟩ := original_strip j.critical (capJ m cur j)
  exact suppression_census m sel cur j non f
    (SparseLows.fork f.critical (mt f.liftOre non) (fun _ hv => (f.top_iff.mp hv).2))

end ThreeEdges.Support.Policy

namespace ThreeEdges
open SimpleGraph BK9 BK9.V3 BK9.V3.Partition Support.Policy

/-- Exclude just the residual Ore witnesses. The census and the
simultaneous boards are constructed in the proof. -/
def OreInput : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Reverse.Minimum G → ∀ (P : Support.Policy V) (r : Sides V) (K : Holds V),
      P.Selected G r K → ∀ b s, (P.chosen G r).current K s → Sink (P.Move G r K b) s →
        ∀ (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V), Witness G (s b) J W →
          FiveOreOn J W → P.OreResidue G s b J W → False

theorem from_ore (cases : OreInput) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k := by
  apply from_witnesses _ k hk
  intro V _ _ G _ m P r K sel b s cur sink J _ W j
  by_cases ore : FiveOreOn J W
  · exact (cases V G m P r K sel b s cur sink J W j ore (ore_residue m sel cur sink j ore)).elim
  exact .inr (nonOre_shape m sel cur j ore)

#print axioms Support.Policy.nonOre_shape
#print axioms from_ore
#check @from_ore
end ThreeEdges
