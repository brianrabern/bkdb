import Partition.MovingOne

/-! # A353 v2 VIII §5, XIII §1. Activation from a moving high at a joint maximum -/

namespace BK9.V3.Partition
open Finset Relation Static HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {p : Position V} {D I W : Finset V}
  {l k : Lift V} {x y : V}

theorem Joint.moving_activation (j : Joint G p D l k) (m : Reverse.Minimum G)
    (d : Descent G J k.state D W) (hx : x ∈ movingHighs k.state J W)
    (eq : k.rows I = anchors G k.state.B x) :
    ∃ P : Slots.Site V, MovingSite G p l I P ∧ P.Activation k.state.H := by
  have w := d.witness
  obtain ⟨c,xi,_,_,a⟩ := j.moving_index m w hx eq
  have f := c.index m j.stage
  have ref := (f.walk m j.back).1
  have four : (movingCarrier G l I \ k.state.H).card = 4 := by
    rw [j.carrier_current m w hx eq,j.stage.carrier_four m f,f.four.card_eq]
  have sub : l.rows I ⊆ movingCarrier G l I := fun _ h =>
    mem_movingCarrier.mpr ⟨.inl h,j.base.off_B m (ref.sub h)⟩
  have pos : (movingPool G p l I ∩ k.state.H).Nonempty :=
    ⟨x,mem_inter.mpr ⟨j.moving_member m w hx eq,(a.wide m).effect m |>.own⟩⟩
  have iff := j.pool_large_iff m w hx eq
  by_cases big : Large G x
  · obtain ⟨X',_,C',seven',_,_,_,_,_,_,hg,_⟩ := j.moving_seven m d hx big
    have xx : x ∈ X' := by
      have mem := show x ∈ highGroup G k.state.B x from mem_highGroup ..
      rw [hg] at mem
      exact (mem_inter.mp mem).1
    have size : (movingCarrier G l I).card ≤ 7 := by
      rw [j.carrier_seven m w hx eq C' xx,seven'.card_eq]
    let P : Slots.Site V :=
      ⟨movingCarrier G l I,l.rows I,movingCarrier G l I,true,ref.four.card_eq,
        sub,Subset.refl _,size,fun _ => sub⟩
    have pool : P.pool = movingPool G p l I := by
      rw [(j.pool_at m w hx eq).1 big]
      exact inter_eq_left.mpr sub
    refine ⟨P,⟨rfl,pool,rfl,iff_of_true rfl (iff.mpr big)⟩,?_,four,?_,?_⟩
    · rw [pool]; exact pos
    · intro no; cases no
    · intro no; cases no
  let P : Slots.Site V :=
    ⟨movingCarrier G l I,l.rows I,movingCarrier G l I ∩ options G p k.state,false,
      ref.four.card_eq,sub,inter_subset_left,j.carrier_small m d hx eq big,by simp⟩
  have pool : P.pool = movingPool G p l I := by
    rw [(j.pool_at m w hx eq).2 big]
    change l.rows I ∩ (movingCarrier G l I ∩ options G p k.state) = _
    rw [← inter_assoc,inter_eq_left.mpr sub]
  refine ⟨P,⟨rfl,pool,rfl,?_⟩,?_,four,?_,?_⟩
  · exact iff_of_false (by simp [P]) (mt iff.mp big)
  · rw [pool]; exact pos
  · intro _ one
    rw [pool] at one
    exact j.moving_one m w hx eq big one
  intro _ two
  rw [pool] at two
  exact j.moving_five m w hx eq big two

end BK9.V3.Partition
