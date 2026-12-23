import Partition.LargeIndex
import InactiveSeven

/-! # A353 v2 VIII §5, XIII §1. Candidates at the joint reference -/

namespace BK9.V3.Partition
open Finset Relation Static HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {p : Position V} {D I W : Finset V}
  {l k : Lift V} {x y : V}

noncomputable def movingPool (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (l : Lift V) (I : Finset V) : Finset V := by
  classical
  exact if ∃ x ∈ l.rows I, Large G x then l.rows I else l.rows I ∩ options G p l.state

theorem movingPool_sub : movingPool G p l I ⊆ l.rows I := by
  classical
  unfold movingPool
  split
  · exact Subset.refl _
  exact inter_subset_left

theorem Joint.moving_index (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W)
    (eq : k.rows I = anchors G k.state.B x) :
    Changing G p D k I ∧ x ∈ l.rows I ∧
      ∃ y r, Initiate G p D k.state x y r := by
  obtain ⟨_,K,c,xk,key⟩ := j.moving_origin m w hx
  have same := k.rows_inj (eq.trans key.symm)
  subst K
  obtain ⟨hi,off⟩ := off_high_iff.mp (mem_movingHighs.mp hx)
  obtain ⟨_,s⟩ := w.typeU_groups m j.stage.tied j.stage.declared
  obtain ⟨_,y,a⟩ := j.starter_reference m (s.off_start (mem_filter.mpr hi) off)
  exact ⟨c,xk,y,_,a⟩

theorem Joint.pool_at (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W)
    (eq : k.rows I = anchors G k.state.B x) :
    (Large G x → movingPool G p l I = l.rows I) ∧
    (¬ Large G x → movingPool G p l I = l.rows I ∩ options G p k.state) := by
  classical
  obtain ⟨c,xi,y,r,a⟩ := j.moving_index m w hx eq
  constructor
  · intro big
    exact ite_eq_left ⟨x,xi,big⟩
  intro small
  have none : ¬ ∃ z ∈ l.rows I, Large G z := by
    rintro ⟨z,mem,big⟩
    have supp := (c.index m j.stage).support m (actualRows_in j.back I mem)
    rw [eq] at supp
    exact small ((a.wide m).large_support m supp big)
  rw [← j.base.tied.toChosen.options_eq (transit_restricted m j.path)]
  exact ite_eq_right none

theorem Joint.moving_member (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W)
    (eq : k.rows I = anchors G k.state.B x) : x ∈ movingPool G p l I := by
  obtain ⟨_,xi,_,_,a⟩ := j.moving_index m w hx eq
  by_cases big : Large G x
  · rw [(j.pool_at m w hx eq).1 big]
    exact xi
  rw [(j.pool_at m w hx eq).2 big]
  have e := (a.wide m).effect m
  have d : Departure G k.state x :=
    ⟨e.own,big,(off_high_iff.mp (mem_movingHighs.mp hx)).2,e.saves⟩
  exact mem_inter.mpr ⟨xi,mem_options.mpr (d.option m j.stage.tied.toBest)⟩

theorem Joint.moving_release (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W)
    (eq : k.rows I = anchors G k.state.B x)
    (hy : y ∈ movingPool G p l I) (out : y ∉ k.state.H) :
    MovingTurn G p D l k (k.advance x y (k.state.turn x y)) := by
  have f := (j.moving_index m w hx eq).1.index m j.stage
  have atL := movingPool_sub hy
  have hit := j.stage.occupant m f (actualRows_in j.back I atL)
    ((j.stage.tied.filled _).resolve_right out)
  refine .move w hx ((f.walk m j.back).1.sub atL) (eq ▸ hit) ?_
  by_cases big : Large G x
  · exact .inl big
  rw [(j.pool_at m w hx eq).2 big] at hy
  exact .inr (mem_options.mp (mem_inter.mp hy).2)

end BK9.V3.Partition
