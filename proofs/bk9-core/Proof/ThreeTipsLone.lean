import ThreeTipsTwinHigh
import ThreeTipsJoint
import MarkChoice

/-! A353 v2 XV §1. A protected high seeing a moving high is inactive
or is the protected member of a shared edge. -/

namespace BK9.V3.Partition
open Finset Static Inactive Relation HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R X : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}
  {l k : Lift V}

namespace WitnessGroups
variable (s : WitnessGroups G J p q D W (typeURows G J q W) T)
    (sep : StartSeparation G p q D)
include s sep

theorem protected_cases (hx : x ∈ protectedSet J W (protectedFours q J W))
    (ha : OffHigh J W (protectedFours q J W) a) (edge : J.Adj x a) :
    x ∈ typeURows G J q W ∨ ∃ z, EdgeTwin G q x z := by
  by_cases u : x ∈ typeURows G J q W
  · exact .inl u
  obtain ⟨hi,on⟩ := protected_iff.mp hx
  have h : x ∈ highs J W := mem_filter.mpr hi
  have eq := s.active_same sep (mem_sdiff.mpr ⟨h,u⟩) (s.off_active ha) edge
  have hit : Completes G (anchors G q.B x) a := by
    rw [eq];exact fun _ b => (mem_anchors.mp b).2
  unfold Off at on
  push Not at on
  obtain ⟨i,R,z,lab,xr⟩ := on
  have c : Protected G q.flip i x R := ⟨s.tied.filled.flip,s.high h,⟨z,lab⟩,xr⟩
  have d : Double G R (anchors G q.B x) x z a :=
    ⟨c.paired s.min s.stable.flip.toGood (s.stable.right.label _ _ _ lab).record,hit,edge.ne.symm⟩
  exact .inr ⟨z,i,R,a,lab,d,(off_high_iff.mp ha).2 _ _ _ lab⟩

theorem inactive_other (hx : x ∈ typeURows G J q W)
    (ha : OffHigh J W (protectedFours q J W) a) (edge : J.Adj x a)
    (hu : u ∈ W) (xu : J.Adj x u) (ne : u ≠ a) (out : u ∉ four T x) :
    u ∈ lowPart J 4 W ∧ ¬ Large G u ∧ Off q.right u ∧
      ¬ ∃ P ⊆ q.B, G.IsNClique 4 P ∧ Completes G P u := by
  obtain ⟨v,low,xv,va,vr,rest⟩ := s.other_low sep hx (s.off_active ha) edge
  obtain ⟨three,sub,cl⟩ := s.inactive_label hx
  have at' : a ∉ T x := fun h => disjoint_left.mp StaticCore.high_low
    (mem_sdiff.mp (s.off_active ha)).1 (sub h)
  have vt : v ∉ T x := fun h => vr (mem_insert_of_mem h)
  have inc : insert v (insert a (T x)) ⊆ anchors J W x := by
    refine insert_subset (mem_anchors.mpr ⟨(mem_filter.mp low).1,xv⟩)
      (insert_subset (mem_anchors.mpr ⟨ha.1.1,edge⟩) ?_)
    exact fun y hy => mem_anchors.mpr ⟨(mem_filter.mp (sub hy)).1,
      cl _ (mem_insert_self ..) _ (mem_insert_of_mem hy)
        (fun e => (s.labelled _ hx).1 (e.symm ▸ hy))⟩
  have eq := eq_of_subset_of_card_le inc (by
    rw [card_insert_of_notMem (by simp [va,vt]),card_insert_of_notMem at',three]
    exact s.cap x (mem_filter.mp (s.inactive hx)).1)
  have mem : u ∈ insert v (insert a (T x)) := by rw [eq];exact mem_anchors.mpr ⟨hu,xu⟩
  have uv := (mem_insert.mp mem).resolve_right (fun h =>
    out (mem_insert_of_mem ((mem_insert.mp h).resolve_left ne)))
  exact uv.symm ▸ And.intro low rest

omit sep in
theorem twin_unique_high (hx : x ∈ highs J W) (twin : EdgeTwin G q x z)
    (ha : HighAt J W a) (hb : HighAt J W b) (xa : J.Adj x a) (xb : J.Adj x b) : a = b := by
  have save (u) (hu : HighAt J W u) := (s.high (mem_filter.mpr hu)).saves s.min s.stable.primary.flip
  have pair := (s.twin_neighbour hx twin (s.full.sub ha.1) (save _ ha) (s.full.edges xa)).2.1
  have same := (s.twin_neighbour hx twin (s.full.sub hb.1) (save _ hb) (s.full.edges xb)).1
  have mem : b ∈ highGroup G q.B x := by rw [highGroup,same];exact mem_highGroup ..
  rw [pair] at mem
  exact (mem_singleton.mp ((mem_insert.mp mem).resolve_left xb.ne.symm)).symm

theorem lone_contact : LoneHighContact J W (protectedFours q J W) := by
  intro x hx a b ha off hb xa xb
  have mov : OffHigh J W (protectedFours q J W) a := ⟨ha,off⟩
  rcases s.protected_cases sep hx mov xa with u | ⟨z,twin⟩
  · by_contra ne
    have out : b ∉ four T x := fun h => disjoint_left.mp StaticCore.high_low (mem_filter.mpr hb)
      ((s.inactive_label u).2.1 ((mem_insert.mp h).resolve_left xb.ne.symm))
    exact disjoint_left.mp StaticCore.high_low (mem_filter.mpr hb)
      (s.inactive_other sep u mov xa hb.1 xb (Ne.symm ne) out).1
  exact s.twin_unique_high (mem_filter.mpr (protected_iff.mp hx).1) twin ha hb xa xb

end WitnessGroups

theorem Joint.lone_high_contact (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) :
    LoneHighContact J W (protectedFours k.state J W) := by
  obtain ⟨_,s⟩ := w.typeU_groups m j.stage.tied j.stage.declared
  exact s.lone_contact (j.start_separation m)

end BK9.V3.Partition
