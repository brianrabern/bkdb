import CycleProjection

/-! # X §1. Contact counts for groups of order four -/

namespace BK9.V3
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C A B X Q : Finset V} {P : Finset (Finset V)} {u v : V}

namespace Static

theorem weight_mono (sub : A ⊆ B) : weight G S P A ≤ weight G S P B :=
  sum_le_sum_of_subset sub

theorem weight_union (dis : Disjoint A B) :
    weight G S P (A ∪ B) = weight G S P A + weight G S P B := sum_union dis

theorem weight_le (hv : v ∈ A) : charge G S P v ≤ weight G S P A :=
  single_le_sum (f := charge G S P) (fun _ _ => Nat.zero_le _) hv

theorem ungrouped_out (hv : v ∈ ungrouped S P) (hq : Q ∈ P) : v ∉ Q := by
  intro vq
  have hit : v ∈ group P v := mem_group.mpr ⟨Q,hq,vq,vq⟩
  rw [(mem_filter.mp hv).2] at hit
  exact notMem_empty _ hit

theorem ungrouped_receipts (hv : v ∈ ungrouped S P) :
    receipts G S P v = degIn G (highs G S) v := by
  apply congrArg card
  ext u
  rw [mem_anchors,mem_anchors]
  change _ ∧ (G.Adj v u ∧ u ∉ group P v) ↔ _
  simp [(mem_filter.mp hv).2]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Component.disjoint (p : Component G A B) (q : Component G A C) (ne : B ≠ C) :
    Disjoint B C := disjoint_left.mpr (fun _ hb hc => ne (p.unique q hb hc))

end Static

namespace StaticCore
variable (m : StaticCore G S P)
include m

theorem ungrouped_low : ungrouped S P ⊆ lowPart G 4 S := by
  intro v hv
  apply (m.high_or_low (mem_filter.mp hv).1).resolve_left
  intro hi
  exact ungrouped_out hv (m.group_mem hi) (m.high_self hi)

theorem ungrouped_degree (hv : v ∈ ungrouped S P) :
    degIn G (lowPart G 4 S) v = 2 + charge G S P v := by
  have lo := m.ungrouped_low hv
  have a := degIn_union (G := G) (high_low (G := G) (S := S)) v
  rw [m.partition,(mem_filter.mp lo).2,← ungrouped_receipts hv] at a
  have := m.low_charge lo
  omega

theorem on_group (hv : v ∈ S \ ungrouped S P) :
    group P v ∈ P ∧ v ∈ group P v := by
  obtain ⟨vs,no⟩ := mem_sdiff.mp hv
  obtain ⟨w,hw⟩ := ne_empty_iff_nonempty.mp
    (show group P v ≠ ∅ from fun h => no (mem_filter.mpr ⟨vs,h⟩))
  obtain ⟨Q,q,vq,_⟩ := mem_group.mp hw
  rw [m.group_eq q vq]
  exact ⟨q,vq⟩

theorem on_position (q : Q ∈ P) (vq : v ∈ Q) : v ∈ S \ ungrouped S P :=
  mem_sdiff.mpr ⟨m.support _ q vq,fun free => ungrouped_out free q vq⟩

theorem high_position (hi : v ∈ highs G S) : v ∈ S \ ungrouped S P :=
  m.on_position (m.group_mem hi) (m.high_self hi)

omit m in
theorem degree_ungrouped (q : Q ∈ P) (v : V) :
    degIn G (ungrouped S P) v ≤ degIn G (S \ Q) v :=
  degIn_mono (fun _ hv => mem_sdiff.mpr ⟨(mem_filter.mp hv).1,ungrouped_out hv q⟩) v

theorem difference : potential G S = ((lowPart G 4 S).card : ℤ) - (highs G S).card :=
  m.critical.potential_low_high m.cap

end StaticCore

namespace Static

structure Eights (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) : Prop extends Static G S P where
  four : ∀ Q ∈ P, Q.card = 4

structure Full (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) : Prop extends Eights G S P where
  all_high : ∀ Q ∈ P, Q ⊆ highs G S

theorem pure (m : Static G S P) (s : (sevenHighs G S P).card = 0)
    (t : (smallHighs G S P).card = 0) : Eights G S P := by
  refine ⟨m,?_⟩
  intro Q q
  obtain ⟨v,vq,hi⟩ := m.contains _ q
  have le := m.size _ q
  have n3 : Q.card ≠ 3 := fun eq => notMem_empty v (card_eq_zero.mp s ▸
    (show v ∈ sevenHighs G S P from mem_filter.mpr ⟨hi,by rw [m.group_eq q vq,eq]⟩))
  have n2 : ¬ Q.card ≤ 2 := fun k => notMem_empty v (card_eq_zero.mp t ▸
    (show v ∈ smallHighs G S P from mem_filter.mpr ⟨hi,by rw [m.group_eq q vq];exact k⟩))
  omega

namespace Eights
variable (m : Eights G S P)
include m

theorem full (d : (eightLows G S P).card = 0) : Full G S P := by
  refine ⟨m,?_⟩
  intro Q q v hv
  apply (m.high_or_low (m.support Q q hv)).resolve_right
  intro lo
  have hit : v ∈ eightLows G S P := mem_filter.mpr ⟨lo,by rw [m.group_eq q hv,m.four Q q]⟩
  rw [card_eq_zero.mp d] at hit
  exact notMem_empty _ hit

theorem zeros : (sevenHighs G S P).card = 0 ∧ (smallHighs G S P).card = 0 := by
  have four (v) (hi : v ∈ highs G S) := m.four _ (m.group_mem hi)
  constructor <;> apply card_eq_zero.mpr <;> apply filter_eq_empty_iff.mpr <;>
    intro v hi <;> rw [four v hi] <;> decide

theorem count : (highs G S).card + (eightLows G S P).card = 4 * (eights P).card := by
  have := m.high_count
  have := m.eight_count
  have := m.zeros
  omega

theorem positions (hv : v ∈ S \ ungrouped S P) :
    degIn G (S \ group P v) v + 3 = degIn G S v := by
  obtain ⟨q,vq⟩ := m.on_group hv
  have add := degIn_union (G := G) (disjoint_sdiff (s := group P v) (t := S)) v
  rw [union_sdiff_of_subset (m.support _ q)] at add
  have := (m.clique _ q).degIn_add_one vq
  have := m.four _ q
  omega

theorem position_cap (v) (hv : v ∈ S \ ungrouped S P) : degIn G (ungrouped S P) v ≤ 2 := by
  obtain ⟨q,vq⟩ := m.on_group hv
  have := StaticCore.degree_ungrouped (G := G) (S := S) q v
  have := m.positions hv
  have := m.cap _ (mem_sdiff.mp hv).1
  omega

theorem low_split : ungrouped S P ∪ eightLows G S P = lowPart G 4 S := by
  apply Subset.antisymm (union_subset m.ungrouped_low (filter_subset ..))
  intro v lo
  by_cases free : v ∈ ungrouped S P
  · exact mem_union_left _ free
  have h := m.on_group (mem_sdiff.mpr ⟨(mem_filter.mp lo).1,free⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨lo,m.four _ h.1⟩)

omit m in
theorem low_disjoint : Disjoint (ungrouped S P) (eightLows G S P) := by
  apply Finset.disjoint_left.mpr
  intro v free low
  have h := (mem_filter.mp low).2
  rw [(mem_filter.mp free).2,card_empty] at h
  omega

theorem low_count : (ungrouped S P).card + (eightLows G S P).card = (lowPart G 4 S).card := by
  rw [← card_union_of_disjoint low_disjoint,m.low_split]

end Eights
end Static
end BK9.V3
