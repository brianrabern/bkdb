import Partition.MovingPool

/-! # A353 v2 XIII §1. The off-label part of a changing support.
All actual occupants belong, including H rows that return later. -/

namespace BK9.V3.Partition
open Finset Relation Static HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {p : Position V} {D I W : Finset V}
  {l k n : Lift V} {x y : V}

noncomputable def movingCarrier (G : SimpleGraph V) (l : Lift V) (I : Finset V) : Finset V := by
  classical
  exact (l.rows I ∪ completions G (l.rows I)).filter (Off l.state.right)

omit [DecidableRel G.Adj] in
@[simp] theorem mem_movingCarrier :
    y ∈ movingCarrier G l I ↔ y ∈ support G (l.rows I) ∧ Off l.state.right y := by
  classical
  simp [movingCarrier,support]

theorem Stage.off_B (g : Stage G p D k) (m : Reverse.Minimum G)
    (yb : y ∈ k.state.B) : Off k.state.right y := by
  have t := g.tied.stable m
  exact fun _ _ _ lab h => disjoint_left.mp t.primary.disj yb ((t.right.label _ _ _ lab).sub h)

theorem Stage.carrier_actual (g : Stage G p D k) (m : Reverse.Minimum G) (f : FourIndex G k I)
    (eq : k.rows I = anchors G k.state.B x) (off : Off k.state.right x)
    (path : ReflTransGen (Transit G p D) k l) :
    actualRows G p D k I ⊆ movingCarrier G l I := by
  intro y h
  have mem := (f.walk m path).1.support m ((g.actualRows_eq path I) ▸ h :
    y ∈ actualRows G p D l I)
  refine mem_movingCarrier.mpr ⟨mem,?_⟩
  rcases (g.reached m path).tied.filled y with yb|yh
  · exact (g.reached m path).off_B m yb
  exact (g.representative m f eq off path h yh).2.1

theorem Stage.carrier_eq (g : Stage G p D k) (m : Reverse.Minimum G) (f : FourIndex G k I)
    (eq : k.rows I = anchors G k.state.B x) (off : Off k.state.right x)
    (left : ReflTransGen (Transit G p D) k l) (right : ReflTransGen (Transit G p D) k n) :
    movingCarrier G l I = movingCarrier G n I := by
  have sub {a b : Lift V} (toA : ReflTransGen (Transit G p D) k a)
      (toB : ReflTransGen (Transit G p D) k b) : movingCarrier G a I ⊆ movingCarrier G b I := by
    intro u hu
    obtain ⟨mem,free⟩ := mem_movingCarrier.mp hu
    rcases (g.reached m toA).tied.filled u with here|own
    · have ha := (f.walk m toA).1
      have hit := mem.resolve_right fun full =>
        ((g.reached m toA).tied.stable m).primary.left _ (insert_subset (by
          exact here) ha.sub) (ha.four.insert full)
      exact g.carrier_actual m f eq off toB (actualRows_in toA I hit)
    have path := (g.terminal _ toA).trans toB
    apply mem_movingCarrier.mpr
    rw [g.support_eq m f toA] at mem
    rw [g.support_eq m f toB]
    exact ⟨mem,(g.reached m toA).off_H m path own free⟩
  exact Subset.antisymm (sub left right) (sub right left)

end BK9.V3.Partition
