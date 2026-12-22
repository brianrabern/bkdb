import FramesGeometry
import DirectTests
import InactiveMovingFamily
import Endgame

/-! # XIV §§3–4, XV §1. The display tests on every actual occurrence -/

namespace BK9.V3.Partition
open Finset HighLabels Direct
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D A B Q R : Finset V}
  {x y z u v a b i w : V} {p q : Position V}
  {K : SimpleGraph V} [DecidableRel K.Adj] {t : V → Finset V} {f : V → V}

variable {l k : Lift V} {P : Finset (Finset V)}

theorem Joint.display_tests (j : Joint G p D l k) (m : Reverse.Minimum G)
    (o : Witness G (k.state.H \ D) J W)
    (r : ProtectedReduction J W (protectedFours k.state J W) t f K R) :
    SmallParents W (protectedFours k.state J W) ∧
    DisplayEdges J W (protectedFours k.state J W) f := by
  obtain ⟨g⟩ := j.direct_geometry m o r
  exact g.tests m o.edges (j.witness_ore m o) r

theorem Joint.no_arrow (j : Joint G p D l k) (m : Reverse.Minimum G)
    (o : Witness G (k.state.H \ D) J W)
    (r : ProtectedReduction J W (protectedFours k.state J W) t f K R)
    (hi : x ∈ protectedSet J W (protectedFours k.state J W))
    (hj : y ∈ protectedSet J W (protectedFours k.state J W)) : ¬ J.Adj x (f y) := by
  obtain ⟨g⟩ := j.direct_geometry m o r
  exact g.no_arrow m o.edges (j.witness_ore m o) r hi hj

namespace MovingSystem
variable (M : MovingSystem G) {s : M.State}

theorem display_tests (o : M.occurs s J W P) (r : ProtectedReduction J W P t f K R) :
    SmallParents W P ∧ DisplayEdges J W P f := by
  obtain ⟨w,rfl⟩ := M.occurs_iff.mp o
  exact (M.at_state s).display_tests M.min w r

omit [DecidableRel J.Adj] in
theorem small_parents (o : M.occurs s J W P) : SmallParents W P := by
  obtain ⟨w,dec,rfl⟩ := o
  have j := M.at_state s
  obtain ⟨t,f,K,dK,R,r⟩ := (j.witness_descent M.min w).all_protected
  exact (j.display_tests M.min w r).1

theorem display_inputs : Slots.DisplayInputs M.family where
  parents o := M.small_parents o
  edges o r := (M.display_tests o r).2
  low o := M.no_candidate_low o

end MovingSystem
end BK9.V3.Partition
