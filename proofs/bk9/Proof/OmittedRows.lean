import OmittedData

/-! # X §4. The two deficient rows and the ordinary low cycles -/

namespace BK9.V3.Static.Omitted
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S X Q C : Finset V} {P : Finset (Finset V)} {x y v u : V}
variable (m : Omitted G S P X x y)
include m

omit [Finite V] in
theorem member : X ∈ P := (mem_filter.mp m.group_four).1

omit [Finite V] in
theorem width : X.card = 4 := (mem_filter.mp m.group_four).2

omit [Finite V] in
theorem deficient (hv : v ∈ ({x,y} : Finset V)) :
    v ∈ lowPart G 4 S ∧ receipts G S P v = 0 ∧ charge G S P v = 2 := by
  have hits : ∃ u ∈ X, v ∈ X ∧ v ≠ u ∧ ¬ G.Adj v u := by
    rw [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨y,m.second,m.first,m.ne,m.missing⟩
    · exact ⟨x,m.first,m.second,m.ne.symm,fun e => m.missing e.symm⟩
  obtain ⟨u,uq,vq,ne,no⟩ := hits
  have lo := (m.high_or_low (m.support _ m.member vq)).resolve_left
    (fun k => no (m.star _ m.member v vq k u uq ne))
  have z := m.zero _ m.member m.width v vq u uq ne no
  have := m.low_charge lo
  exact ⟨lo,z,by omega⟩

omit [Finite V] in
theorem pair_sub : ({x,y} : Finset V) ⊆ X :=
  insert_subset m.first (singleton_subset_iff.mpr m.second)

theorem other (hv : v ∈ S) (no : v ∉ ({x,y} : Finset V)) : charge G S P v = 0 := by
  have sub := m.pair_sub.trans (m.support X m.member)
  have le := weight_mono (G := G) (S := S) (P := P) (insert_subset hv sub)
  rw [weight,sum_insert no,sum_pair m.ne,(m.deficient (mem_insert_self ..)).2.2,
    (m.deficient (mem_insert_of_mem (mem_singleton_self _))).2.2] at le
  have := m.bounds
  omega

theorem four (q : Q ∈ P) : Q.card = 4 := by
  obtain ⟨z,zq,hi⟩ := m.contains _ q
  have miss : z ∉ ({x,y} : Finset V) := fun k =>
    disjoint_left.mp StaticCore.high_low hi (m.deficient k).1
  have h := m.other (m.support _ q zq) miss
  rw [charge,ite_eq_left hi,m.group_eq q zq] at h
  have := m.size Q q
  omega

theorem high_mate (q : Q ∈ P) (vq : v ∈ Q) (no : v ∉ ({x,y} : Finset V)) : v ∈ highs G S := by
  apply (m.high_or_low (m.support Q q vq)).resolve_right
  intro lo
  have h := m.low_charge lo
  rw [m.other (m.support Q q vq) no,Nat.add_zero] at h
  have four := m.four q
  have sub : Q.erase v ⊆ anchors G S v := by
    intro u hu
    obtain ⟨ne,uq⟩ := mem_erase.mp hu
    refine mem_anchors.mpr ⟨m.support Q q uq,?_⟩
    by_contra non
    have := m.zero Q q four v vq u uq ne.symm non
    omega
  have le : receipts G S P v ≤ degIn G (S \ Q) v := by
    apply card_le_card
    intro z hz
    obtain ⟨hi,e⟩ := mem_anchors.mp hz
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hi).1,by rw [← m.group_eq q vq];exact e.2⟩,e.1⟩
  have sub' : Q.erase v ⊆ anchors G Q v :=
    fun _ hu => mem_anchors.mpr ⟨(mem_erase.mp hu).2,(mem_anchors.mp (sub hu)).2⟩
  have min : (Q.erase v).card ≤ degIn G Q v := card_le_card sub'
  rw [card_erase_of_mem vq] at min
  have sum := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := S)) v
  rw [union_sdiff_of_subset (m.support Q q),(mem_filter.mp lo).2] at sum
  omega

theorem free (lo : v ∈ lowPart G 4 S) (no : v ∉ ({x,y} : Finset V)) : v ∈ ungrouped S P := by
  by_contra miss
  obtain ⟨q,vq⟩ := m.on_group (mem_sdiff.mpr ⟨(mem_filter.mp lo).1,miss⟩)
  exact disjoint_left.mp StaticCore.high_low (m.high_mate q vq no) lo

theorem pair_high : X \ {x,y} ⊆ highs G S :=
  fun _ h => m.high_mate m.member (mem_sdiff.mp h).1 (mem_sdiff.mp h).2

omit [Finite V] in
theorem pair_size : (X \ {x,y}).card = 2 := by
  rw [card_sdiff_of_subset m.pair_sub,m.width,card_pair m.ne]

theorem pair_contacts (hv : v ∈ ({x,y} : Finset V)) :
    anchors G (highs G S) v = X \ {x,y} := by
  ext u
  rw [mem_anchors,mem_sdiff]
  constructor
  · rintro ⟨hi,e⟩
    have uq : u ∈ X := by
      by_contra no
      have pos : 0 < receipts G S P v := degIn_pos_iff.mpr
        ⟨u,hi,e,by rw [m.group_eq m.member (m.pair_sub hv)];exact no⟩
      rw [(m.deficient hv).2.1] at pos
      omega
    exact ⟨uq,fun h => disjoint_left.mp StaticCore.high_low hi (m.deficient h).1⟩
  rintro ⟨uq,no⟩
  have hi := m.high_mate m.member uq no
  exact ⟨hi,(m.star _ m.member u uq hi v (m.pair_sub hv) (fun eq => no (eq.symm ▸ hv))).symm⟩

theorem two (lo : v ∈ lowPart G 4 S) : degIn G (highs G S) v = 2 := by
  by_cases k : v ∈ ({x,y} : Finset V)
  · rw [degIn,m.pair_contacts k,m.pair_size]
  have h := m.low_charge lo
  rw [ungrouped_receipts (m.free lo k),m.other (mem_filter.mp lo).1 k,Nat.add_zero] at h
  exact h

theorem regular (v) (lo : v ∈ lowPart G 4 S) : degIn G (lowPart G 4 S) v = 2 := by
  have h := degIn_union (G := G) (StaticCore.high_low (S := S) (G := G)) v
  rw [m.partition,(mem_filter.mp lo).2,m.two lo] at h
  omega

theorem ext_cap (v) (hi : v ∈ highs G S) : degIn G (ungrouped S P) v ≤ 2 := by
  have le := StaticCore.degree_ungrouped (G := G) (S := S) (m.group_mem hi) v
  have add := degIn_union (G := G) (disjoint_sdiff (s := group P v) (t := S)) v
  rw [union_sdiff_of_subset (m.support _ (m.group_mem hi)),(mem_filter.mp hi).2] at add
  have := m.group_degree hi
  have := m.four (m.group_mem hi)
  omega

end BK9.V3.Static.Omitted
