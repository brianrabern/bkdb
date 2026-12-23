import Partition.ProtectedChecks
import TerminalLabel

/-! # A353 v2 XV §§5.2–5.3. All label tests on the actual moving family -/

namespace BK9.V3.Partition.MovingSystem
open Finset Slots Static HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J K : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel K.Adj] {W S R T : Finset V}
  {P Q : Finset (Finset V)} {x y : V}
  (A : MovingSystem G) {s t : A.State} {n h : A.Node}

theorem label_moving (o : A.occurs s J W P) (label : T ∈ P)
    (next : A.occurs t K S Q) (tri : LowTriangle K S R x y)
    (xn : x ∈ A.restriction.family.pool n) (yh : y ∈ A.restriction.family.pool h) :
    Disjoint T R := by
  have mv : MovingTerminal A.family t K S Q R x y n h := ⟨next,tri,xn,yh⟩
  rw [A.family_pool] at xn yh
  have tied := (A.at_state t).stage.tied
  have g := tied.stable A.min
  obtain ⟨i,z,lab⟩ := A.label_book o label t
  apply disjoint_left.mpr
  intro u ut ur
  exact mv.off_label A.min g.primary.flip tied.filled.flip g.right
    (A.carrier_off t (A.pool_carrier n xn)) (A.carrier_off t (A.pool_carrier h yh))
    ur i T z lab ut

theorem label_tests : LabelTests A.family where
  fixed := A.fixed_labels
  seven := fun s n _ => (A.four_positions s n).ge
  moving := by
    intro s t J K W S P Q T R x y n h _ o label next tri xn yh
    exact A.label_moving o label next tri xn yh
  misses := by
    intro s J W P p T y a n _ o label tri hi occ pa u ut
    rw [A.occupied_eq] at occ
    exact A.protected_misses o label tri hi occ pa ut
  unchanged := by
    intro s J W P p T y a n _ o label _ hi occ pa t atH
    rw [A.occupied_eq] at occ
    exact A.protected_unchanged o label hi occ pa atH
  spare := by
    intro s J W P p T y a n _ o label tri hi occ pa t atH u ut
    rw [A.occupied_eq] at occ
    exact A.protected_spare o label tri hi occ pa atH ut

end BK9.V3.Partition.MovingSystem
