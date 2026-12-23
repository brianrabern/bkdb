import InactiveRestriction

/-! The large branch of the moving turns consists precisely of complete
sevens after S11. The current and reference B positions have one index. -/
namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

variable {l k : Lift V}

namespace Joint
variable (j : Joint G p D l k) (m : Reverse.Minimum G)
include j m


theorem moving_seven (d : Descent G J k.state D W)
    (hx : x ∈ movingHighs k.state J W) (large : Large G x) :
    ∃ X I, CompleteClass G X ∧ G.IsNClique 7 X ∧ x ∈ l.rows I ∧
      l.rows I = X ∩ l.state.B ∧ k.rows I = X ∩ k.state.B ∧
      k.rows I = anchors G k.state.B x ∧ Changing G p D k I ∧
      (l.rows I).card = 4 ∧ highGroup G k.state.B x = X ∩ k.state.H ∧
      (highGroup G k.state.B x).card = 3 ∧ (l.rows I ∩ k.rows I).Nonempty := by
  have hi := (mem_movingHighs.mp hx).1
  have h : High G k.state.H x := ⟨J,W,d.witness.enlarge sdiff_subset,hi.1,_,hi.2.ge⟩
  obtain ⟨X,c,xx,hg,bg,size⟩ := h.group_large m j.stage.tied large
  have seven := c.full.resolve_right (d.no_eight x hi X xx)
  obtain ⟨_,I,ch,xi,eq⟩ := j.moving_origin m d.witness hx
  have f := ch.index m j.stage
  have old := (f.walk m j.back).1
  have sub : l.rows I ⊆ X := by
    intro u hu
    have hit := f.support m (actualRows_in j.back I hu)
    rw [eq] at hit
    rcases hit with now | full
    · rw [bg] at now
      exact (mem_inter.mp now).1
    have mem : u ∈ highGroup G k.state.B x := mem_completions.mpr full
    rw [hg] at mem
    exact (mem_inter.mp mem).1
  have ref : l.rows I = X ∩ l.state.B := by
    refine Subset.antisymm (subset_inter sub old.sub) ?_
    intro u hu
    obtain ⟨ux,ub⟩ := mem_inter.mp hu
    by_contra out
    exact (j.base.tied.stable m).primary.left _ (insert_subset ub old.sub)
      (old.four.insert fun v hv => c.clique ux (sub hv) (fun e => out (e ▸ hv)))
  refine ⟨X,I,c,seven,xi,ref,eq.trans bg,eq,ch,old.four.card_eq,hg,?_,?_⟩
  · have := seven.card_eq
    omega
  apply not_disjoint_iff_nonempty_inter.mp
  intro dis
  have inside : k.rows I ⊆ X := by rw [eq,bg]; exact inter_subset_left
  have le := card_le_card (union_subset sub inside)
  rw [card_union_of_disjoint dis,old.four.card_eq,f.four.card_eq,seven.card_eq] at le
  contradiction


end Joint
end BK9.V3.Partition
