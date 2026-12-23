import Partition.Joint

/-! # A353 v2 VIII §1. Moving B occupants have no off-node attachments -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D I J : Finset V} {l k : Lift V} {x y : V}

/-- At the first exit from B we see the index containing x.
Its actual occupants on the initial B lie in the initial four. -/
theorem Stage.mobile_index (g : Stage G p D l) (m : Reverse.Minimum G)
    (xb : x ∈ l.state.B) (mob : Histories.Mobile G p D l x) :
    ∃ I, Changing G p D l I ∧ x ∈ l.rows I := by
  obtain ⟨k,path,hit⟩ := mob
  induction path with
  | refl => exact (disjoint_left.mp (g.tied.stable m).primary.disj xb hit).elim
  | @tail n k walk step ih =>
    obtain ⟨u,v,a,_⟩ := step
    rw [(a.wide m).right] at hit
    rcases mem_insert.mp hit with e | old
    · subst v
      obtain ⟨I,f,eq,_⟩ := a.index (l := n) m
      have f' := (f.walk m (g.terminal _ walk)).1
      refine ⟨I,⟨n,walk,u,x,_,a,eq⟩,?_⟩
      exact g.occupant m f' (actualRows_in walk I (by rw [eq]; exact ((a.wide m).effect m).hit)) xb
    exact ih (mem_erase.mp old).2

theorem Stage.mobile_full (g : Stage G p D l) (m : Reverse.Minimum G)
    (f : FourIndex G l I) (xi : x ∈ l.rows I) (mob : Histories.Mobile G p D l x)
    (yb : y ∈ l.state.B) (edge : G.Adj x y) : y ∈ l.rows I := by
  obtain ⟨_,_,walk,hit⟩ := mob.move m g.tied (f.sub xi)
  have deg := walk.touched (Histories.wide m p) m (f.sub xi) hit
  rw [Histories.four_degree f.sub f.four xi] at deg
  by_contra out
  have pos : 0 < degIn G (l.state.B \ l.rows I) x :=
    card_pos.mpr ⟨y,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨yb,out⟩,edge⟩⟩
  omega

theorem Stage.mobile_separate (g : Stage G p D l) (m : Reverse.Minimum G)
    (c : Changing G p D l I) (f : FourIndex G l J) (diff : I ≠ J)
    (xi : x ∈ l.rows I) (mob : Histories.Mobile G p D l x) (yj : y ∈ l.rows J) :
    ¬ G.Adj x y :=
  fun e => disjoint_left.mp (c.separate m f diff)
    (g.mobile_full m (c.index m g) xi mob (f.sub yj) e) yj

theorem Joint.separate (j : Joint G p D l k) (m : Reverse.Minimum G)
    (c : Changing G p D k I) (f : FourIndex G k J) (diff : I ≠ J)
    (xi : x ∈ actualRows G p D k I) (xh : x ∈ k.state.H) (xb : x ∈ l.state.B)
    (yj : y ∈ actualRows G p D k J) (yb : y ∈ l.state.B) : ¬ G.Adj x y := by
  have base := c.reached j.stage j.back
  have ff := (f.walk m j.back).1
  rw [← j.base.actualRows_eq j.path I] at xi
  rw [← j.base.actualRows_eq j.path J] at yj
  exact j.base.mobile_separate m base ff diff (j.base.occupant m (base.index m j.base) xi xb)
    ⟨k,j.path,xh⟩ (j.base.occupant m ff yj yb)

end BK9.V3.Partition
