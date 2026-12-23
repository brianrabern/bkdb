import ThreeTipsExterior
import Partition.MovingCarrier

/-! A353 v2 XV §1. A low seeing three moving highs lies on one of
their nodes. This works for arbitrary triples, without partners. -/

namespace BK9.V3.Partition
open Finset Static Inactive Relation HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R X : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}
  {l k : Lift V}
  {I : Finset V} {c : V}

namespace Joint
variable (j : Joint G p D l k) (m : Reverse.Minimum G) (w : Witness G (k.state.H \ D) J W)
include j m w

theorem three_moving (hu : u ∈ lowPart J 4 W) (three : X.card = 3)
    (all : ∀ x ∈ X, OffHigh J W (protectedFours k.state J W) x ∧ J.Adj u x) :
    Off k.state.right u ∧ ∃ x ∈ X, Completes G (anchors G k.state.B x) u := by
  obtain ⟨_,s⟩ := w.typeU_groups m j.stage.tied j.stage.declared
  constructor
  · intro i R z lab ur
    have label := s.stable.right.label _ _ _ lab
    have dis : Disjoint X (R.erase u) := disjoint_left.mpr fun _ h hit =>
      (off_high_iff.mp (all _ h).1).2 _ _ _ lab (mem_erase.mp hit).2
    have inc : X ∪ R.erase u ⊆ Histories.cyclicRows G k.state.H u := by
      refine union_subset ?_ (Histories.four_cyclic label.four label.sub ur)
      exact fun _ h => Histories.witness_cycles s.full (mem_filter.mp hu).1
        (mem_anchors.mpr ⟨(all _ h).1.1.1,w.edges (all _ h).2⟩)
    have bound := (card_le_card inc).trans
      (Histories.cyclic_bounds m s.stable.primary.flip s.full (mem_filter.mp hu).1).2
    rw [card_union_of_disjoint dis,card_erase_of_mem ur,label.four.card_eq,three] at bound
    contradiction
  by_contra! no
  apply j.no_external_triple m w _ hu X three
  intro x hx
  obtain ⟨high,notU⟩ := mem_sdiff.mp (s.off_active (all _ hx).1)
  exact ⟨high,fun h => notU (mem_typeURows.mpr ⟨high,h⟩),(all _ hx).2,no _ hx⟩

theorem moving_carrier_hit (hu : u ∈ lowPart J 4 W) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : OffHigh J W (protectedFours k.state J W) a)
    (hb : OffHigh J W (protectedFours k.state J W) b)
    (hc : OffHigh J W (protectedFours k.state J W) c)
    (ua : J.Adj u a) (ub : J.Adj u b) (uc : J.Adj u c) :
    ∃ x ∈ ({a,b,c} : Finset V), x ∈ movingHighs k.state J W ∧
      ∃ I, k.rows I = anchors G k.state.B x ∧ x ∈ movingPool G p l I ∧
        u ∈ movingCarrier G l I := by
  have all (x) (hx : x ∈ ({a,b,c} : Finset V)) :
      OffHigh J W (protectedFours k.state J W) x ∧ J.Adj u x := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨ha,ua⟩
    · exact ⟨hb,ub⟩
    exact ⟨hc,uc⟩
  have three : ({a,b,c} : Finset V).card = 3 := by simp [ab,ac,bc]
  obtain ⟨off,x,hx,comp⟩ := j.three_moving m w hu three all
  have mov := mem_movingHighs.mpr (all _ hx).1
  obtain ⟨_,I,ch,_,eq⟩ := j.moving_origin m w mov
  refine ⟨x,hx,mov,I,eq,j.moving_member m w mov eq,mem_movingCarrier.mpr ⟨?_,?_⟩⟩
  · rw [j.stage.support_eq m (ch.index m j.stage) j.back,eq]
    exact .inr comp
  exact j.stage.off_H m j.back (mem_sdiff.mp (w.sub (mem_filter.mp hu).1)).1 off

theorem protected_low_carrier
    (hx : x ∈ protectedSet J W (protectedFours k.state J W))
    (ha : OffHigh J W (protectedFours k.state J W) a)
    (hb : OffHigh J W (protectedFours k.state J W) b)
    (xa : J.Adj x a) (ab : J.Adj a b) (hu : u ∈ lowPart J 4 W) (xu : J.Adj x u)
    (out : ∀ Q ∈ protectedFours k.state J W, x ∈ Q → u ∉ Q)
    (f : FourIndex G l I) : u ∉ movingCarrier G l I := by
  intro hit
  have cur := (f.walk m j.path).1
  have mem := (mem_movingCarrier.mp hit).1
  rw [← j.base.support_eq m f j.path] at mem
  have own := (mem_sdiff.mp (w.sub (mem_filter.mp hu).1)).1
  exact j.protected_low m w hx ha hb xa ab hu xu out ⟨_,cur.sub,cur.four,
    mem.resolve_left (fun h => disjoint_right.mp (j.stage.tied.stable m).primary.disj own (cur.sub h))⟩

end Joint
end BK9.V3.Partition
