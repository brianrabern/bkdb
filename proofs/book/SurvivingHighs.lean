import Suppress

/-! # Reading the original witness from the suppressed graph -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

noncomputable abbrev coreSet (J : SimpleGraph V) (W : Finset V) := W \ interiors J W
noncomputable abbrev lowsOf (F : SimpleGraph V) [DecidableRel F.Adj] (X : Finset V) :=
  lowPart F 4 X
noncomputable abbrev tops (F : SimpleGraph V) [DecidableRel F.Adj] (X : Finset V) :=
  X \ lowsOf F X

namespace Strip
variable (f : Strip J W (interiors J W) F)
include f

theorem top_iff : v ∈ tops F (coreSet J W) ↔ HighAt F (coreSet J W) v := by
  classical
  simp only [tops,lowsOf,lowPart,mem_sdiff,mem_filter,HighAt]
  apply and_congr_right
  intro h
  have := f.cap v (mem_sdiff.mpr h)
  have := f.critical.min_degree (mem_sdiff.mpr h)
  unfold coreSet
  rw [and_iff_right h]
  omega

theorem unchanged (hv : v ∈ coreSet J W) (lo : degIn J W v = 4) :
    anchors F (coreSet J W) v = anchors J W v :=
  (f.contacts v hv).resolve_right (fun k => by have := k.1; omega)

theorem survivor (hv : v ∈ tops F (coreSet J W)) :
    Surviving J W v ∧ anchors F (coreSet J W) v = anchors J W v := by
  classical
  obtain ⟨hs,hi⟩ := f.top_iff.mp hv
  have eq := (f.contacts v hs).resolve_right (fun k => by exact absurd (hi.symm.trans k.2.1) (by decide))
  refine ⟨⟨(mem_sdiff.mp hs).1,(hi.symm.trans (congrArg Finset.card eq)).le,?_⟩,eq⟩
  rintro ⟨y,L,T,p,four⟩
  have meet := (p.ore_join f.source).first
  obtain ⟨z,zt,e⟩ := meet
  have zs := (mem_anchors.mp (eq.ge (mem_anchors.mpr ⟨p.rsub zt,e⟩))).1
  exact (mem_sdiff.mp zs).2 (mem_filter.mpr ⟨p.rsub zt,_,_,_,_,p,four,zt⟩)

theorem keep_high (h : CriticalOn J W) (cap : ∀ v ∈ W, degIn J W v ≤ 5)
    (sv : Surviving J W v) : v ∈ tops F (coreSet J W) := by
  classical
  have keep := survives h cap sv.1 sv.2.1 sv.2.2
  have vs : v ∈ coreSet J W := mem_sdiff.mpr ⟨sv.1,fun e => keep.1 (mem_filter.mp e).2⟩
  have eq := (f.contacts _ vs).resolve_right (by
    rintro ⟨_,_,z,zi,vz⟩
    exact keep.2 _ vz (mem_filter.mp zi).2)
  exact f.top_iff.mpr ⟨vs,(congrArg Finset.card eq).trans (le_antisymm (cap _ sv.1) sv.2.1)⟩

theorem low_neighbour (vw : v ∈ W) (lo : degIn J W v = 4) (out : ¬ Interior J W v) :
    v ∈ lowsOf F (coreSet J W) ∧ anchors F (coreSet J W) v = anchors J W v := by
  classical
  have vs : v ∈ coreSet J W := mem_sdiff.mpr ⟨vw,fun h => out (mem_filter.mp h).2⟩
  have eq := f.unchanged vs lo
  exact ⟨mem_filter.mpr ⟨vs,(congrArg Finset.card eq).trans lo⟩,eq⟩

theorem top_edge (hv : v ∈ tops F (coreSet J W)) (us : u ∈ coreSet J W) :
    F.Adj v u ↔ J.Adj v u := by
  have eq := (f.survivor hv).2
  exact ⟨fun e => (mem_anchors.mp (eq.le (mem_anchors.mpr ⟨us,e⟩))).2,
    fun e => (mem_anchors.mp (eq.ge (mem_anchors.mpr ⟨(mem_sdiff.mp us).1,e⟩))).2⟩

theorem lost_high (cap : ∀ v ∈ W, degIn J W v ≤ 5) (ne : interiors J W ≠ ∅) :
    ∃ x ∈ lowsOf F (coreSet J W), degIn J W x = 5 := by
  classical
  obtain ⟨v,hv⟩ := ne_empty_iff_nonempty.mp ne
  obtain ⟨x,y,L,T,p,four,vt⟩ := (mem_filter.mp hv).2
  obtain ⟨_,_,_,_,hx,_⟩ := boundary_count f.source p (cap _ p.hx) (cap _ p.hy)
  have xs : x ∈ coreSet J W := mem_sdiff.mpr ⟨p.hx,by
    intro e
    have := interior_low f.source cap x (mem_filter.mp e).2
    omega⟩
  refine ⟨x,mem_filter.mpr ⟨xs,?_⟩,hx⟩
  rcases f.contacts x xs with eq | h
  · obtain ⟨z,zt,xz⟩ := (p.ore_join f.source).first
    have zs := (mem_anchors.mp (eq.ge (mem_anchors.mpr ⟨p.rsub zt,xz⟩))).1
    exact False.elim ((mem_sdiff.mp zs).2 (mem_filter.mpr ⟨p.rsub zt,_,_,_,_,p,four,zt⟩))
  exact h.2.1

end Strip
end ThreeEdges.Support.Policy
