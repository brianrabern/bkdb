import FramesLow
import DirectGeometry
import InactiveOre

/-! # XIV §4. Direct geometry for all original protected displays at once -/

namespace BK9.V3.Partition
open Finset HighLabels Direct
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D A B Q R : Finset V}
  {x y z u v a b i w : V} {p q : Position V}
  {K : SimpleGraph V} [DecidableRel K.Adj] {t : V → Finset V} {f : V → V}

variable {l k : Lift V}

theorem Descent.direct_geometry (d : Descent G J q D W) (m : Reverse.Minimum G)
    (h : Tied G p q) (decl : Declared G q D) (sep : StartSeparation G p q D)
    (r : ProtectedReduction J W (protectedFours q J W) t f K R) :
    Nonempty (Direct.Geometry G J W (protectedFours q J W) t f) := by
  choose w s using fun x (hx : x ∈ protectedSet J W (protectedFours q J W)) =>
    d.frame_tip m h r hx
  exact ⟨{
    frame := fun i hi => (s i hi).frame
    placed := fun i hi => (s i hi).positioned
    wing := fun i hi _ => (s i hi).wing
    wing_low := fun i hi _ => (s i hi).wing_low
    isolated_low := fun i hi => (s i hi).isolated_low decl sep
    away := fun i hi j hj => (s i hi).away (s j hj)
    split := fun i hi j hj => (s i hi).split (s j hj)
    adjacent_low := fun i hi j hj => (s i hi).adjacent_low (s j hj) decl sep
  }⟩

theorem Joint.direct_geometry (j : Joint G p D l k) (m : Reverse.Minimum G)
    (s : Witness G (k.state.H \ D) J W)
    (r : ProtectedReduction J W (protectedFours k.state J W) t f K R) :
    Nonempty (Direct.Geometry G J W (protectedFours k.state J W) t f) :=
  (j.witness_descent m s).direct_geometry m j.stage.tied j.stage.declared (j.start_separation m) r

theorem Joint.protected_apart (j : Joint G p D l k) (m : Reverse.Minimum G)
    (s : Witness G (k.state.H \ D) J W)
    (hi : x ∈ protectedSet J W (protectedFours k.state J W))
    (hj : y ∈ protectedSet J W (protectedFours k.state J W)) : ¬ J.Adj x y := by
  obtain ⟨t,f,K,dK,R,r⟩ := (j.witness_descent m s).all_protected
  obtain ⟨g⟩ := j.direct_geometry m s r
  exact g.protected_apart m s.edges (j.witness_ore m s) r hi hj

end BK9.V3.Partition
