import InactiveTurns

/-! XII §4. Apply the witness conclusions throughout the restricted walks
of XIII §1. The unfiltered right book is constant, while a different
subfamily of its labels may contain highs in different witnesses. -/
namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

open Relation
variable {l k n : Lift V}

theorem protectedFours_congr (eq : q.right = p.right) :
    protectedFours q J W = protectedFours p J W := by
  ext Q
  simp only [mem_protectedFours,eq]

namespace Joint
variable (j : Joint G p D l k) (m : Reverse.Minimum G)
include j m

/-- Every off-label high was on reference B and is on the indexed row
of its opposite four there. -/
theorem moving_origin (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W) :
    x ∈ l.state.B ∧ ∃ I, Changing G p D k I ∧ x ∈ l.rows I ∧
      k.rows I = anchors G k.state.B x := by
  obtain ⟨hi,off⟩ := off_high_iff.mp (mem_movingHighs.mp hx)
  obtain ⟨_,s⟩ := w.typeU_groups m j.stage.tied j.stage.declared
  obtain ⟨old,_,a⟩ := j.starter_reference m (s.off_start (mem_filter.mpr hi) off)
  obtain ⟨I,f,eq,c⟩ := a.index (l := k) m
  have atK := a.departure_row (l := k) m eq
  rw [← j.base.actualRows_eq j.path I] at atK
  exact ⟨old,I,c,j.base.occupant m (f.walk m j.back).1 atK old,eq⟩

theorem restricted_labels (path : ReflTransGen (MovingTurn G p D l) k n)
    (w : Witness G (n.state.H \ D) J W) :
    HighLabels J W (protectedFours k.state J W) ∧ SquareCovered J W := by
  obtain ⟨cur,eq,_⟩ := j.moving_walk m path
  rw [← protectedFours_congr eq]
  exact ⟨cur.witness_labels m w,cur.witness_squares m w⟩

theorem restricted_witness (path : ReflTransGen (MovingTurn G p D l) k n) :
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj) (W : Finset V),
      Witness G (n.state.H \ D) J W ∧ (∀ ⦃u v⦄, J.Adj u v → u ∈ W ∧ v ∈ W) ∧
      HighLabels J W (protectedFours k.state J W) ∧ SquareCovered J W := by
  classical
  have cur := (j.moving_walk m path).1
  obtain ⟨J,W,w,support⟩ := (cur.all _ cur.path).witness
  exact ⟨J,_,W,w,support,j.restricted_labels m path w⟩

/-- Only the original-witness Ore conclusion at the reached maximum
is needed here. The walk may have used other witnesses throughout. -/
theorem restricted_descent (path : ReflTransGen (MovingTurn G p D l) k n)
    (w : Witness G (n.state.H \ D) J W) (ore : FiveOreOn J W) :
    Descent G J n.state D W ∧
      ∃ (tri : V → Finset V) (mate : V → V) (K : SimpleGraph V)
        (_ : DecidableRel K.Adj) (R : Finset V),
        ProtectedReduction J W (protectedFours k.state J W) tri mate K R ∧
        WitnessGroups G J p n.state D W (typeURows G J n.state W) tri ∧
        W.card = R.card + 4 * (protectedFours k.state J W).card := by
  obtain ⟨cur,eq,_⟩ := j.moving_walk m path
  obtain ⟨tri,mate,K,inst,R,r,s,_,_,size⟩ := cur.protected_family m w ore
  rw [← protectedFours_congr eq]
  exact ⟨cur.low_splits_of_ore m w ore,tri,mate,K,inst,R,r,s,size⟩

end Joint
end BK9.V3.Partition
