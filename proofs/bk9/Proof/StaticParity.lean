import StaticCharge

/-! # IX §2. Group sizes and parity -/

namespace BK9.V3
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q X : Finset V} {P : Finset (Finset V)} {v : V}

namespace Static
def eightHighs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V)) :=
  (highs G S).filter fun v => (group P v).card = 4

def singleHighs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V)) :=
  (highs G S).filter fun v => (group P v).card = 1

end Static

namespace StaticCore
variable (m : StaticCore G S P)
include m

theorem high_count : (highs G S).card = (eightHighs G S P).card +
    (sevenHighs G S P).card + (smallHighs G S P).card := by
  rw [eightHighs,sevenHighs,smallHighs,card_filter,card_filter,card_filter,
    ← sum_add_distrib,← sum_add_distrib]
  conv_lhs => rw [← mul_one (highs G S).card, ← sum_const_nat (f := fun _ => 1) (by simp)]
  apply sum_congr rfl
  intro v hv
  have := m.size _ (m.group_mem hv)
  split_ifs <;> omega

theorem eight_count : (eightHighs G S P).card + (eightLows G S P).card =
    4 * (eights P).card := by
  have eq : eightHighs G S P ∪ eightLows G S P = (eights P).biUnion id := by
    ext v
    rw [mem_union,eightHighs,eightLows,mem_filter,mem_filter,mem_biUnion]
    constructor
    · intro h
      obtain ⟨_,size⟩ := or_and_right.mpr h
      have ne := card_pos.mp (show 0 < (group P v).card by omega)
      obtain ⟨u,hu⟩ := ne
      obtain ⟨Q,q,vq,_⟩ := mem_group.mp hu
      rw [m.group_eq q vq] at size
      exact ⟨Q,mem_filter.mpr ⟨q,size⟩,vq⟩
    · rintro ⟨Q,hq,hv⟩
      obtain ⟨q,size⟩ := mem_filter.mp hq
      change v ∈ Q at hv
      rw [m.group_eq q hv]
      exact or_and_right.mp ⟨m.high_or_low (m.support _ q hv),size⟩
  have dis : Disjoint (eightHighs G S P) (eightLows G S P) :=
    high_low.mono (filter_subset ..) (filter_subset ..)
  have pair : Set.PairwiseDisjoint (↑(eights P) : Set (Finset V)) id := by
    intro Q q R r ne
    exact m.disjoint Q (mem_filter.mp q).1 R (mem_filter.mp r).1 ne
  rw [← card_union_of_disjoint dis,eq,card_biUnion pair]
  have four (Q) (q : Q ∈ eights P) : (id Q).card = 4 := (mem_filter.mp q).2
  rw [sum_congr rfl four,sum_const,smul_eq_mul,mul_comm]

theorem even_highs : (highs G S).card % 2 = 0 := by
  have order := card_union_of_disjoint (high_low (G := G) (S := S))
  rw [m.partition] at order
  have dh := m.critical.potential_low_high m.cap
  have ep := potential_eq G S
  unfold highs at order ⊢
  omega

theorem parity : ((sevenHighs G S P).card + (smallHighs G S P).card +
    (eightLows G S P).card) % 2 = 0 := by
  have := m.high_count
  have := m.eight_count
  have := m.even_highs
  omega

theorem high_charge : weight G S P (highs G S) = (sevenHighs G S P).card +
    2 * (smallHighs G S P).card + (singleHighs G S P).card := by
  rw [weight,sevenHighs,smallHighs,singleHighs,card_filter,card_filter,card_filter,
    mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  have := m.size _ (m.group_mem hv)
  have := card_pos.mpr (show (group P v).Nonempty from ⟨v,m.high_self hv⟩)
  rw [charge,ite_eq_left hv]
  split_ifs <;> omega

theorem charge_split :
    weight G S P S = (sevenHighs G S P).card + 2 * (smallHighs G S P).card +
      (singleHighs G S P).card + weight G S P (lowPart G 4 S) := by
  rw [← m.high_charge]
  have eq := sum_union (f := charge G S P) (high_low (G := G) (S := S))
  rw [m.partition] at eq
  exact eq

theorem charge_bound (pay : ∀ v ∈ eightLows G S P, 1 ≤ charge G S P v) :
    (sevenHighs G S P).card + 2 * (smallHighs G S P).card +
      (singleHighs G S P).card + (eightLows G S P).card ≤ weight G S P S := by
  rw [m.charge_split]
  refine Nat.add_le_add_left ?_ _
  rw [eightLows,card_filter,weight]
  apply sum_le_sum
  intro v hv
  split
  · exact pay v (mem_filter.mpr ⟨hv,by assumption⟩)
  · omega

end StaticCore

namespace Static
variable (m : Static G S P)
include m

theorem eight_cost (hv : v ∈ eightLows G S P) : 1 ≤ charge G S P v := by
  obtain ⟨lo,size⟩ := mem_filter.mp hv
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (group P v).card by omega)
  obtain ⟨Q,q,vq,_⟩ := mem_group.mp hw
  have eq := m.group_eq q vq
  rw [eq] at size
  have add := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := S)) v
  rw [union_sdiff_of_subset (m.support _ q),(mem_filter.mp lo).2] at add
  have := (m.clique Q q).degIn_add_one vq
  have le : receipts G S P v ≤ degIn G (S \ Q) v := by
    apply card_le_card
    intro u hu
    obtain ⟨hi,e⟩ := mem_anchors.mp hu
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hi).1,eq ▸ e.2⟩,e.1⟩
  have := m.low_charge lo
  omega

theorem base_charge :
    (sevenHighs G S P).card + 2 * (smallHighs G S P).card +
      (singleHighs G S P).card + (eightLows G S P).card ≤ weight G S P S :=
  m.charge_bound (fun _ h => m.eight_cost h)

variable [Finite V]

/-- With any small high the potential is two. In the two-small case both
highs lie in order-two groups. Their groups need not be distinct. -/
theorem small_cases (pos : 0 < (smallHighs G S P).card) :
    potential G S = 2 ∧
    (((smallHighs G S P).card = 2 ∧ (sevenHighs G S P).card = 0 ∧
      (eightLows G S P).card = 0 ∧ ∀ v ∈ smallHighs G S P, (group P v).card = 2) ∨
    ((smallHighs G S P).card = 1 ∧ (sevenHighs G S P).card + (eightLows G S P).card = 1)) := by
  have := m.parity
  have := m.base_charge
  have := m.total_charge
  have := m.bounds
  refine ⟨by omega,?_⟩
  by_cases one : (smallHighs G S P).card = 1
  · exact .inr ⟨one,by omega⟩
  refine .inl ⟨by omega,by omega,by omega,?_⟩
  intro v hv
  obtain ⟨hi,k⟩ := mem_filter.mp hv
  have := card_pos.mpr (show (group P v).Nonempty from ⟨v,m.high_self hi⟩)
  by_contra ne
  have := card_pos.mpr (show (singleHighs G S P).Nonempty from
    ⟨v,mem_filter.mpr ⟨hi,by omega⟩⟩)
  omega

end Static
end BK9.V3
