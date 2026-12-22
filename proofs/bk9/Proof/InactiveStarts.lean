import InactiveJoint
import Partition.JointChoices

/-! The three starter shapes of ThreeTipsStarts all meet the alternatives
test at the joint maximum. This discharges StartSeparation for the witness. -/
namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

variable {l k : Lift V}

namespace Joint
variable (j : Joint G p D l k) (m : Reverse.Minimum G)
include j m

theorem starter_reference (st : GroupStart G p k.state D x) :
    x ∈ l.state.B ∧ ∃ y, Initiate G p D k.state x y (k.state.turn x y) := by
  cases st with
  | single only y step =>
    refine ⟨?_,y,step⟩
    obtain ⟨I,f,eq,_⟩ := step.index (l := k) m
    have sub : actualRows G p D k I ⊆ insert x (k.rows I) := by
      intro v hv
      have h := f.support m hv
      rw [eq,only.support_eq] at h
      rw [eq]
      exact h
    refine j.alternatives m step eq (singleton_subset_iff.mpr ((step.wide m).effect m).hit) ?_ ?_
    · intro t ht
      rw [mem_singleton.mp ht]
      exact ⟨_,step⟩
    rw [card_singleton]
    exact (card_le_card sub).trans ((card_insert_le ..).trans (by rw [f.four.card_eq]))
  | ordinary small a b diff first second =>
    refine ⟨?_,a,first⟩
    obtain ⟨I,f,eq,_⟩ := first.index (l := k) m
    have sub : ({a,b} : Finset V) ⊆ anchors G k.state.B x :=
      insert_subset ((first.wide m).effect m).hit
        (singleton_subset_iff.mpr ((second.wide m).effect m).hit)
    refine j.alternatives m first eq sub ?_ ?_
    · intro t ht
      rcases mem_insert.mp ht with rfl | h
      · exact ⟨_,first⟩
      rw [mem_singleton.mp h]
      exact ⟨_,second⟩
    rw [card_pair diff]
    exact j.stage.actual_six m f (first.departure_row m eq) small
  | large _ size all =>
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (anchors G k.state.B x).card by omega)
    exact ⟨j.four_choices m (all y hy) (fun _ h => ⟨_,all _ h⟩),y,all y hy⟩

theorem starter_separation : StartSeparation G p k.state D := by
  intro x y a b e
  obtain ⟨xb,_,u⟩ := j.starter_reference m a
  obtain ⟨yb,_,v⟩ := j.starter_reference m b
  obtain ⟨I,_,eq,c⟩ := u.index (l := k) m
  obtain ⟨F,f,h,_⟩ := v.index (l := k) m
  have same : I = F := by
    by_contra ne
    exact j.separate m c f ne (u.departure_row m eq) ((u.wide m).effect m).own xb
      (v.departure_row m h) yb e
  exact eq.symm.trans ((congrArg k.rows same).trans h)

theorem witness_labels (w : Witness G (k.state.H \ D) J W) :
    HighLabels J W (protectedFours k.state J W) :=
  w.labels_of_starts m j.stage.tied j.stage.declared (j.starter_separation m)

theorem witness_squares (w : Witness G (k.state.H \ D) J W) : SquareCovered J W :=
  (j.witness_labels m w).covered

theorem low_splits_of_ore (w : Witness G (k.state.H \ D) J W) (ore : FiveOreOn J W) :
    Descent G J k.state D W :=
  w.descent m j.stage.tied (w.off_of_starts m j.stage.tied j.stage.declared (j.starter_separation m)) ore

theorem descent_of_cap (w : Witness G (k.state.H \ D) J W) (no : NoExternalTriple G J k.state W)
    (exclude : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (X : Finset V)
      (P : Finset (Finset V)), Static K X P → False) :
    Descent G J k.state D W :=
  j.descent_of_tests m w (j.starter_separation m) no exclude

end Joint
end BK9.V3.Partition
