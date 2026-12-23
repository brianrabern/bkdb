import ThreeTipsLone

/-! A353 v2 XV §1. A moving neighbour of a protected high having
a further moving neighbour forces type U at the protected high. -/

namespace BK9.V3.Partition
open Finset Static Inactive Relation HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R X : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}
  {l k : Lift V}

namespace WitnessGroups
variable (s : WitnessGroups G J p q D W (typeURows G J q W) T)
    (sep : StartSeparation G p q D)
include s

theorem same_as_twin (hx : x ∈ protectedSet J W (protectedFours q J W))
    (ha : OffHigh J W (protectedFours q J W) a) (xa : J.Adj x a)
    (twin : EdgeTwin G q x z) :
    anchors G q.B x = anchors G q.B a ∧ highGroup G q.B x = {x,a} ∧ ¬ Large G a := by
  have h := s.high (mem_sdiff.mp (s.off_active ha)).1
  exact s.twin_neighbour (mem_filter.mpr (protected_iff.mp hx).1) twin h.mem
    (h.saves s.min s.stable.primary.flip) (s.full.edges xa)

theorem inactive_exterior (hx : x ∈ typeURows G J q W)
    (out : ∀ Q ∈ protectedFours q J W, x ∈ Q → u ∉ Q) : u ∉ four T x := by
  obtain ⟨_,i,z,lab⟩ := s.labelled _ hx
  have mem : x ∈ four T x := mem_insert_self ..
  exact out _ (mem_protectedFours.mpr ⟨⟨i,z,lab⟩,x,mem,s.inactive hx⟩) mem

include sep

theorem paired_moving_inactive (hx : x ∈ protectedSet J W (protectedFours q J W))
    (ha : OffHigh J W (protectedFours q J W) a) (hb : OffHigh J W (protectedFours q J W) b)
    (xa : J.Adj x a) (ab : J.Adj a b) : x ∈ typeURows G J q W := by
  rcases s.protected_cases sep hx ha xa with done | ⟨z,twin⟩
  · exact done
  obtain ⟨same,pair,_⟩ := s.same_as_twin hx ha xa twin
  have eq := s.active_same sep (s.off_active ha) (s.off_active hb) ab
  have mem : b ∈ highGroup G q.B x := by rw [highGroup,same,eq];exact mem_highGroup ..
  rw [pair] at mem
  have bx := (mem_insert.mp mem).resolve_right fun h => ab.ne.symm (mem_singleton.mp h)
  exact ((protected_iff.mp hx).2 (bx ▸ (off_high_iff.mp hb).2)).elim

end WitnessGroups

theorem Joint.protected_low (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W)
    (hx : x ∈ protectedSet J W (protectedFours k.state J W))
    (ha : OffHigh J W (protectedFours k.state J W) a)
    (hb : OffHigh J W (protectedFours k.state J W) b)
    (xa : J.Adj x a) (ab : J.Adj a b) (hu : u ∈ lowPart J 4 W) (xu : J.Adj x u)
    (out : ∀ Q ∈ protectedFours k.state J W, x ∈ Q → u ∉ Q) :
    ¬ ∃ Q ⊆ k.state.B, G.IsNClique 4 Q ∧ Completes G Q u := by
  obtain ⟨_,s⟩ := w.typeU_groups m j.stage.tied j.stage.declared
  have sep := j.start_separation m
  have inactive := s.paired_moving_inactive sep hx ha hb xa ab
  have ne : u ≠ a := fun e => disjoint_left.mp StaticCore.high_low (mem_filter.mpr ha.1) (e ▸ hu)
  exact (s.inactive_other sep inactive ha xa (mem_filter.mp hu).1 xu ne
    (s.inactive_exterior inactive out)).2.2.2

end BK9.V3.Partition
