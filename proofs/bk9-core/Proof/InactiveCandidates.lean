import InactivePlacement
import HistoriesLimit

/-! The three-contact bound for occupied candidates. None of the candidates
needs to be a high at this state. -/
namespace BK9.V3.Partition
open Finset Static HighLabels Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D I Q : Finset V}
  {P : Finset (Finset V)} {x y u v a b c : V}

namespace MovingSystem
variable (A : MovingSystem G) {s t : A.State} {i h : A.Node}

variable {r : A.Node} {X : Finset V}

omit [DecidableRel J.Adj] in
theorem three_off (o : A.occurs s J W P) (hu : u ∈ W) (size : X.card = 3)
    (all : ∀ x ∈ X, x ∈ Histories.cyclicRows G (A.H s) u ∧ Off s.val.state.right x) :
    Off s.val.state.right u := by
  intro z Q v lab uq
  have h := ((A.at_state s).stage.tied.stable A.min)
  have f := h.right.label z Q v lab
  have full := (A.witness o).enlarge (show A.H s \ A.D ⊆ A.H s from sdiff_subset)
  have dis : Disjoint X (Q.erase u) :=
    disjoint_left.mpr fun _ hx hq => (all _ hx).2 z Q v lab (mem_erase.mp hq).2
  have sub : X ∪ Q.erase u ⊆ Histories.cyclicRows G (A.H s) u :=
    union_subset (fun _ hx => (all _ hx).1)
      (Histories.four_cyclic f.four f.sub uq)
  have le := (card_le_card sub).trans (Histories.cyclic_bounds A.min h.primary.flip full hu).2
  rw [card_union_of_disjoint dis,size,card_erase_of_mem uq,f.four.card_eq] at le
  contradiction

theorem candidate_cap (o : A.occurs s J W P) (hu : u ∈ lowPart J 4 W)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ai : a ∈ A.pool i ∩ A.H s) (bh : b ∈ A.pool h ∩ A.H s) (cr : c ∈ A.pool r ∩ A.H s)
    (ua : G.Adj u a) (ub : G.Adj u b) (uc : G.Adj u c) :
    u ∈ A.carrier i ∨ u ∈ A.carrier h ∨ u ∈ A.carrier r := by
  obtain ⟨pa,ha⟩ := mem_inter.mp ai
  obtain ⟨pb,hb⟩ := mem_inter.mp bh
  obtain ⟨pc,hc⟩ := mem_inter.mp cr
  have old := A.witness o
  have uw := (mem_filter.mp hu).1
  have own := (mem_sdiff.mp (old.sub uw)).1
  have touched {i : A.Node} {x : V} (p : x ∈ A.pool i) (h : x ∈ A.H s) (e : G.Adj u x) :=
    (mem_sdiff.mp (Histories.new_cyclic A.min A.joint.base (A.at_state s).path own
      ((A.ref_four i).sub (A.pool_sub i p)) h e)).1
  have off := A.three_off o uw (card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩) (by
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl)
    · exact ⟨touched pa ha ua,A.carrier_off s (A.pool_carrier i pa)⟩
    · exact ⟨touched pb hb ub,A.carrier_off s (A.pool_carrier h pb)⟩
    exact ⟨touched pc hc uc,A.carrier_off s (A.pool_carrier r pc)⟩)
  rw [A.carrier_iff own,A.carrier_iff own,A.carrier_iff own]
  simp only [off,and_true]
  exact Histories.three_complete A.min (A.at_state s) old uw ab ac bc (A.ref_four i)
    (A.ref_four h) (A.ref_four r) (A.pool_sub i pa) (A.pool_sub h pb) (A.pool_sub r pc)
    ha hb hc ua ub uc

end MovingSystem
end BK9.V3.Partition
