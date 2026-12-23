import MinimumCycles

/-! # XI §2. The cases with no charge above the base -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q : Finset V} {P : Finset (Finset V)} {v u : V}

def sevens (P : Finset (Finset V)) := P.filter fun Q => Q.card = 3

namespace Minimum
variable (m : Minimum G S P)
include m

omit [Finite V] in
theorem seven_image : (sevenHighs G S P).image (group P) = sevens P := by
  ext Q
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hi,k⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m.group_mem hi,k⟩
  intro h
  obtain ⟨q,k⟩ := mem_filter.mp h
  obtain ⟨x,xq,hi⟩ := m.contains _ q
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hi,by rw [m.group_eq q xq,k]⟩,m.group_eq q xq⟩

theorem partitions : S.card = (ungrouped S P).card + 3 * (sevens P).card +
    4 * (eights P).card := by
  have eq : S \ ungrouped S P = P.biUnion id := by
    ext v
    rw [mem_biUnion]
    constructor
    · intro h
      exact ⟨_,(m.on_group h).1,(m.on_group h).2⟩
    rintro ⟨Q,q,vq⟩
    exact m.on_position q vq
  have dis : Set.PairwiseDisjoint (↑P : Set (Finset V)) id :=
    fun Q q R r ne => m.disjoint Q q R r ne
  have h := card_sdiff_add_card_eq_card (show ungrouped S P ⊆ S from filter_subset ..)
  rw [eq,card_biUnion dis] at h
  have sum : ∑ Q ∈ P, (id Q).card = 3 * (sevens P).card + 4 * (eights P).card := by
    rw [sevens,eights,card_filter,card_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro Q q
    change Q.card = _
    have := (toCliques m.toStatic).three_or_four m.zero q
    split_ifs <;> omega
  omega

end Minimum

structure Tight (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) : Prop extends Minimum G S P where
  tight : extras G S P (lowPart G 4 S) = 0

namespace Tight
variable (m : Tight G S P)
include m

omit [Finite V] in
theorem none (lo : v ∈ lowPart G 4 S) : extra G S P v = 0 :=
  Nat.eq_zero_of_le_zero ((extra_le lo).trans m.tight.le)

theorem closed (lo : v ∈ lowPart G 4 S) (pos : v ∈ S \ ungrouped S P)
    (hu : u ∈ lowPart G 4 S) (e : G.Adj v u) : u ∈ group P v := by
  by_contra no
  have k : 0 < degIn (exterior G P) (lowPart G 4 S) v := degIn_pos_iff.mpr ⟨u,hu,e,no⟩
  rw [(toCliques m.toStatic).external_low m.zero lo pos,m.none lo] at k
  omega

theorem whole (p : Component G (ungrouped S P) C) :
    Component G (lowPart G 4 S) C := by
  apply ungrouped_component m.toStaticCore p
  intro v hv w hw e
  by_contra no
  have pos : w ∈ S \ ungrouped S P := mem_sdiff.mpr ⟨(mem_filter.mp hw).1,no⟩
  exact ungrouped_out (p.sub hv) (m.on_group pos).1
    (m.closed hw pos (m.ungrouped_low (p.sub hv)) e.symm)

theorem cycle_data (p : Component G (ungrouped S P) C) : CycleData G S P C := by
  apply Static.cycle_data m.toStatic m.zero (m.whole p) _ p.sub
  intro z hz
  have eq := m.none (m.ungrouped_low (p.sub hz))
  rw [free_extra (p.sub hz)] at eq
  rw [(m.whole p).degree hz,m.ungrouped_degree (p.sub hz),eq]

theorem outside_empty (pot : potential G S = 2) : (ungrouped S P).card = 0 := by
  by_contra! nz
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
  obtain ⟨C,p,_⟩ := component_exists G hv
  have := m.only_one (m.cycle_data p)
  omega

end Tight

theorem Minimum.four_exists (m : Minimum G S P) : 0 < (eights P).card := by
  by_contra! no
  have := m.high_count
  have := m.zero
  have := m.four_high
  have := m.eight_count
  have := m.counts
  have := m.order_split
  have := m.difference
  have := m.partitions
  have tight : Tight G S P := ⟨m,by omega⟩
  have := tight.outside_empty (by omega)
  omega

namespace Tight
variable (m : Tight G S P)
include m

theorem four_counts (pot : potential G S = 2) :
    (sevens P).card = 2 ∧ (sevenHighs G S P).card = 2 ∧ (eightLows G S P).card = 2 ∧
    (eights P).card = 1 ∧ (eightHighs G S P).card = 2 := by
  have := m.high_count
  have := m.zero
  have := m.eight_count
  have := m.counts
  have := m.tight
  have := m.partitions
  have := m.outside_empty pot
  have := m.order_split
  have := m.difference
  have := m.four_exists
  have : (sevens P).card ≤ (sevenHighs G S P).card := m.seven_image ▸ card_image_le
  omega

end Tight
end BK9.V3.Static
