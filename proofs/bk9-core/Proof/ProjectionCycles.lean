import CycleColour

/-! # IX §3. The one-edge projection cannot be non-Ore -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
variable [DecidableRel H.Adj] {S X Q : Finset V} {P : Finset (Finset V)} {v x y : V}

theorem zero_charge (zero : weight G S P X = 0) (hv : v ∈ X) : charge G S P v = 0 := by
  have le : charge G S P v ≤ weight G S P X :=
    single_le_sum (f := charge G S P) (fun _ _ => Nat.zero_le _) hv
  omega

theorem group_degree_bound (m : StaticCore G S P) (Q : Finset V) :
    edgeDegree (X ∩ highs G S) (group P) Q ≤ 4 := by
  by_cases q : Q ∈ P
  · refine le_trans (card_le_card ?_) (m.size Q q)
    intro u hu
    obtain ⟨h,e⟩ := mem_filter.mp hu
    exact e ▸ m.high_self (mem_inter.mp h).2
  · have eq : ((X ∩ highs G S).filter fun u => group P u = Q) = ∅ := by
      exact filter_eq_empty_iff.mpr (fun u hu e => q (e ▸ m.group_mem (mem_inter.mp hu).2))
    rw [edgeDegree,eq,card_empty]
    omega

theorem zero_ungrouped (m : Static G S P) (closed : LowClosed G S X)
    (zero : weight G S P X = 0) (hv : v ∈ X ∩ lowPart G 4 S) : group P v = ∅ := by
  by_contra no
  obtain ⟨u,hu⟩ := ne_empty_iff_nonempty.mp no
  obtain ⟨Q,q,vq,_⟩ := mem_group.mp hu
  obtain ⟨w,wq,wh⟩ := m.contains Q q
  have ne : w ≠ v := by
    rintro rfl
    exact disjoint_left.mp StaticCore.high_low wh (mem_inter.mp hv).2
  have wx := closed v hv w (m.support _ q wq) (m.star _ q w wq wh v vq ne).symm
  have z := zero_charge zero wx
  rw [charge,ite_eq_left wh,m.group_eq q wq] at z
  have size := m.size Q q
  have four : (group P v).card = 4 := by rw [m.group_eq q vq]; omega
  have := m.eight_cost (mem_filter.mpr ⟨(mem_inter.mp hv).2,four⟩)
  have := zero_charge zero (mem_inter.mp hv).1
  omega

namespace Projection
variable (p : Projection G S H X)
include p

theorem low_regular (m : Static G S P) (zero : weight G S P X = 0)
    (hv : v ∈ X ∩ lowPart G 4 S) :
    v ∈ lowPart H 4 X ∧ degIn H (X ∩ lowPart G 4 S) v = 2 := by
  obtain ⟨vx,lo⟩ := mem_inter.mp hv
  have d : degIn H X v = 4 := by
    rw [degIn,p.low_star hv]
    exact (mem_filter.mp lo).2
  have eq : anchors H (X ∩ highs G S) v = anchors (exterior G P) (highs G S) v := by
    have empty := zero_ungrouped m p.closed zero hv
    ext u
    rw [mem_anchors,mem_anchors,mem_inter]
    have edge : u ∈ X ∧ H.Adj v u ↔ u ∈ S ∧ G.Adj v u := by
      rw [← mem_anchors,p.low_star hv,mem_anchors]
    change (u ∈ X ∧ u ∈ highs G S) ∧ H.Adj v u ↔
      u ∈ highs G S ∧ G.Adj v u ∧ u ∉ group P v
    have su : u ∈ highs G S → u ∈ S := fun h => (mem_filter.mp h).1
    rw [empty]
    simp only [notMem_empty,not_false_eq_true,and_true]
    tauto
  have high : degIn H (X ∩ highs G S) v = receipts G S P v := congrArg card eq
  have cut : Disjoint (X ∩ highs G S) (X ∩ lowPart G 4 S) :=
    StaticCore.high_low.mono inter_subset_right inter_subset_right
  have step := degIn_union (G := H) cut v
  rw [m.local_partition p.sub.1,high,d] at step
  have := m.low_charge lo
  have := zero_charge zero vx
  exact ⟨mem_filter.mpr ⟨vx,d⟩,by omega⟩

theorem high_capacity (m : Static G S P) (zero : weight G S P X = 0)
    (hv : v ∈ X ∩ highs G S) : degIn H (X ∩ lowPart G 4 S) v ≤ 2 := by
  obtain ⟨vx,hi⟩ := mem_inter.mp hv
  have sub : anchors H (X ∩ lowPart G 4 S) v ⊆ anchors (exterior G P) S v := by
    intro w hw
    obtain ⟨low,e⟩ := mem_anchors.mp hw
    have old : v ∈ anchors G S w := by
      rw [← p.low_star low]
      exact mem_anchors.mpr ⟨vx,e.symm⟩
    have empty := zero_ungrouped m p.closed zero low
    have no : w ∉ group P v := by rw [same_group,empty]; simp
    exact mem_anchors.mpr ⟨p.sub.1 (mem_inter.mp low).1,(mem_anchors.mp old).2.symm,no⟩
  have le : degIn H (X ∩ lowPart G 4 S) v ≤ degIn (exterior G P) S v := card_le_card sub
  rw [m.exterior_degree hi,zero_charge zero vx] at le
  exact le

theorem one_ore [Finite V] (m : Static G S P) (hx : x ∈ highs G S) (hy : y ∈ highs G S)
    (h : OneMissing G H X x y) (one : removed H G X = 1) : FiveOreOn H X := by
  by_contra no
  have zero := ((p.one_bounds m.toStaticCore one).2.2.2 no).2.2
  let D := X ∩ lowPart G 4 S
  have low : D ⊆ lowPart H 4 X := fun _ hv => (p.low_regular m zero hv).1
  have reg (v) (hv : v ∈ D) : degIn H D v = 2 := (p.low_regular m zero hv).2
  have outside : X \ D = X ∩ highs G S := by
    have dis : Disjoint (X ∩ highs G S) D :=
      StaticCore.high_low.mono inter_subset_right inter_subset_right
    rw [← union_sdiff_cancel_right dis]
    change _ = (X ∩ highs G S ∪ (X ∩ lowPart G 4 S)) \ D
    rw [m.local_partition p.sub.1]
  apply p.critical.bad
  apply colour_cycle_rows (group P) low reg _ _ (x := x) (y := y) _ _ h.ne
  · rw [outside]
    intro u hu v hv e
    rcases (h.adj u (mem_inter.mp hu).1 v (mem_inter.mp hv).1).mp e with old | pair
    · have uh := (mem_inter.mp hu).2
      have k := m.separate _ uh _ (mem_inter.mp hv).2 old
      exact .inl (m.group_eq (m.group_mem uh) k).symm
    · exact .inr (Sym2.eq_iff.mp pair)
  · rw [outside]
    exact fun _ hv => p.high_capacity m zero hv
  · rw [outside]
    exact group_degree_bound m.toStaticCore
  · rw [outside]
    exact mem_inter.mpr ⟨h.hu,hx⟩
  · rw [outside]
    exact mem_inter.mpr ⟨h.hv,hy⟩

end Projection
end BK9.V3.Static
