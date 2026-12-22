import OmittedColour
import DoubledColour

/-! # XI. Grouped rows, exterior low degrees and charges per component -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q C A : Finset V} {P : Finset (Finset V)} {x y v u : V}

def smallRows (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) := (lowPart G 4 S).filter (fun v => (group P v).card = 2)

def rowCost (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V))
    (v : V) := extra G S P v + if v ∈ smallRows G S P then 1 else 0

def rowTotal (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V))
    (A : Finset V) := ∑ v ∈ A, rowCost G S P v

theorem row_total : rowTotal G S P A =
    extras G S P A + (A ∩ smallRows G S P).card := by
  rw [rowTotal,show A ∩ smallRows G S P = A.filter (· ∈ smallRows G S P) from by ext;simp]
  unfold rowCost
  rw [sum_add_distrib,← card_filter,extras]

theorem row_mono (sub : A ⊆ C) : rowTotal G S P A ≤ rowTotal G S P C :=
  sum_le_sum_of_subset sub

theorem row_union (dis : Disjoint A C) :
    rowTotal G S P (A ∪ C) = rowTotal G S P A + rowTotal G S P C := sum_union dis

theorem row_le (hv : v ∈ C) : rowCost G S P v ≤ rowTotal G S P C :=
  single_le_sum (f := rowCost G S P) (fun _ _ => Nat.zero_le _) hv

theorem external_self (hv : v ∈ ungrouped S P) :
    degIn (exterior G P) C v = degIn G C v := by
  apply congrArg card
  ext u
  rw [mem_anchors,mem_anchors]
  change _ ∧ (G.Adj v u ∧ u ∉ group P v) ↔ _
  simp [(mem_filter.mp hv).2]

theorem small_not_free (hv : v ∈ smallRows G S P) : v ∉ ungrouped S P := by
  intro free
  have h := (mem_filter.mp hv).2
  rw [(mem_filter.mp free).2,card_empty] at h
  omega

theorem toCliques (m : Static G S P) : Cliques G S P := ⟨m.toStaticCore,m.clique⟩

namespace Cliques
variable (m : Cliques G S P)
include m

theorem low_group_size (lo : v ∈ lowPart G 4 S) (q : Q ∈ P) (vq : v ∈ Q) :
    2 ≤ Q.card ∧ Q.card ≤ 4 := by
  obtain ⟨a,aq,hi⟩ := m.contains Q q
  have ne : v ≠ a := fun eq => disjoint_left.mp StaticCore.high_low (eq.symm ▸ hi) lo
  exact ⟨one_lt_card.mpr ⟨v,vq,a,aq,ne⟩,m.size Q q⟩

theorem small_count : (smallRows G S P).card ≤ (smallHighs G S P).card := by
  have sub : smallRows G S P ⊆ (smallHighs G S P).biUnion (mates P) := by
    intro v hv
    obtain ⟨lo,two⟩ := mem_filter.mp hv
    obtain ⟨q,vq⟩ := m.on_group (mem_sdiff.mpr ⟨(mem_filter.mp lo).1,small_not_free hv⟩)
    obtain ⟨x,hx,hi⟩ := m.contains _ q
    have ne : v ≠ x := fun eq => disjoint_left.mp StaticCore.high_low (eq.symm ▸ hi) lo
    have same := m.group_eq q hx
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hi,by rw [same,two]⟩,
      mem_erase.mpr ⟨ne,same.symm ▸ vq⟩⟩
  have bound (x) (hx : x ∈ smallHighs G S P) : (mates P x).card ≤ 1 := by
    obtain ⟨hi,small⟩ := mem_filter.mp hx
    rw [mates,card_erase_of_mem (m.high_self hi)]
    omega
  have le := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum bound))
  simpa using le

theorem low_cover : (lowPart G 4 S).card ≤ (ungrouped S P).card + (smallRows G S P).card +
    (eightLows G S P).card + 2 * (sevenHighs G S P).card := by
  have sub : lowPart G 4 S ⊆ ungrouped S P ∪ smallRows G S P ∪ eightLows G S P ∪
      (sevenHighs G S P).biUnion (mates P) := by
    intro v lo
    simp only [mem_union]
    by_cases free : v ∈ ungrouped S P
    · exact .inl (.inl (.inl free))
    obtain ⟨q,vq⟩ := m.on_group (mem_sdiff.mpr ⟨(mem_filter.mp lo).1,free⟩)
    have := m.low_group_size lo q vq
    by_cases two : (group P v).card = 2
    · exact .inl (.inl (.inr (mem_filter.mpr ⟨lo,two⟩)))
    by_cases four : (group P v).card = 4
    · exact .inl (.inr (mem_filter.mpr ⟨lo,four⟩))
    obtain ⟨x,hx,hi⟩ := m.contains _ q
    have ne : v ≠ x := fun eq => disjoint_left.mp StaticCore.high_low (eq.symm ▸ hi) lo
    have same := m.group_eq q hx
    exact .inr (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hi,by rw [same];omega⟩,
      mem_erase.mpr ⟨ne,same.symm ▸ vq⟩⟩)
  have size (x) (hx : x ∈ sevenHighs G S P) : (mates P x).card = 2 := by
    obtain ⟨hi,three⟩ := mem_filter.mp hx
    rw [mates,card_erase_of_mem (m.high_self hi),three]
  have le := (card_le_card sub).trans (card_union_le ..)
  have := card_union_le (ungrouped S P ∪ smallRows G S P) (eightLows G S P)
  have := card_union_le (ungrouped S P) (smallRows G S P)
  have bound := card_biUnion_le (s := sevenHighs G S P) (t := mates P)
  rw [sum_const_nat size] at bound
  omega

theorem exterior_row (lo : v ∈ lowPart G 4 S) :
    degIn (exterior G P) (lowPart G 4 S) v =
      rowCost G S P v + (if v ∈ ungrouped S P then 2 else 0) := by
  unfold rowCost
  by_cases free : v ∈ ungrouped S P
  · have miss : v ∉ smallRows G S P := fun h => small_not_free h free
    rw [external_self free,m.ungrouped_degree free,ite_eq_left free,
      ite_eq_right miss,free_extra free]
    omega
  rw [ite_eq_right free]
  obtain ⟨q,vq⟩ := m.on_group (mem_sdiff.mpr ⟨(mem_filter.mp lo).1,free⟩)
  have := m.low_group_size lo q vq
  have := m.exterior_degree_low lo q vq
  have := m.low_charge lo
  simp only [smallRows,eightLows,extra,mem_filter,lo,true_and]
  split_ifs <;> omega

theorem small_adj (hv : v ∈ smallRows G S P) (lo : u ∈ lowPart G 4 S)
    (e : G.Adj v u) : u ∉ group P v := by
  obtain ⟨vl,two⟩ := mem_filter.mp hv
  obtain ⟨q,vq⟩ := m.on_group (mem_sdiff.mpr ⟨(mem_filter.mp vl).1,small_not_free hv⟩)
  obtain ⟨x,hx,hi⟩ := m.contains _ q
  intro uq
  have eq : ({v,u} : Finset V) = group P v := eq_of_subset_of_card_le
    (insert_subset vq (singleton_subset_iff.mpr uq)) (by rw [card_pair e.ne,two])
  rw [← eq,mem_insert,mem_singleton] at hx
  rcases hx with eq | eq
  · exact disjoint_left.mp StaticCore.high_low (eq ▸ hi) vl
  exact disjoint_left.mp StaticCore.high_low (eq ▸ hi) lo

theorem exterior_even (p : Component (exterior G P) (lowPart G 4 S) C) :
    rowTotal G S P C % 2 = 0 := by
  have row (v) (hv : v ∈ C) : degIn (exterior G P) C v = rowCost G S P v +
      (if v ∈ ungrouped S P then 2 else 0) := (p.degree hv).trans (m.exterior_row (p.sub hv))
  have sum : degreeSum (exterior G P) C = rowTotal G S P C +
      (C.filter (· ∈ ungrouped S P)).card * 2 := by
    rw [degreeSum,sum_congr rfl row,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,rowTotal]
  have := potential_eq (exterior G P) C
  have := potential_degreeSum (exterior G P) C
  omega

end Cliques
end BK9.V3.Static
