import LargeEights

/-! # IX §4. Counting retained old highs through their grouped low mates -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] {S C A B X Q : Finset V}
variable {P : Finset (Finset V)} {x y u v : V}

def offEight (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (X : Finset V) :=
  (X ∩ highs G S).filter fun v => (group P v).card ≠ 4

namespace BigProjection
variable (p : BigProjection G S P C A B x H X)
include p

theorem charged : (offEight G S P X).card + (X ∩ eightLows G S P).card ≤ 2 := by
  have dis : Disjoint (offEight G S P X) (X ∩ eightLows G S P) :=
    StaticCore.high_low.mono ((filter_subset ..).trans inter_subset_right)
      (inter_subset_right.trans (filter_subset ..))
  have sub : offEight G S P X ∪ (X ∩ eightLows G S P) ⊆ X :=
    union_subset ((filter_subset ..).trans inter_subset_left) inter_subset_left
  have pay (u) (hu : u ∈ offEight G S P X ∪ (X ∩ eightLows G S P)) :
      1 ≤ charge G S P u := by
    rcases mem_union.mp hu with k | k
    · obtain ⟨h,ne⟩ := mem_filter.mp k
      have hi := (mem_inter.mp h).2
      have := p.cycle.data.size _ (p.cycle.data.group_mem hi)
      rw [charge,ite_eq_left hi]
      omega
    · exact p.cycle.data.eight_cost (mem_inter.mp k).2
  have le := (sum_le_sum pay).trans (sum_le_sum_of_subset sub)
  rw [sum_const,smul_eq_mul,mul_one,card_union_of_disjoint dis] at le
  have := p.small
  unfold weight at *
  omega

theorem high_bound : localHighs G S X ≤
    (offEight G S P X).card + (X ∩ eightLows G S P).card * 3 := by
  let D := X ∩ eightLows G S P
  let takes (v : V) := (group P v).erase v
  have cover : X ∩ highs G S ⊆ offEight G S P X ∪ D.biUnion takes := by
    intro a ha
    obtain ⟨ax,hi⟩ := mem_inter.mp ha
    by_cases four : (group P a).card = 4
    · have q : group P a ∈ eights P := mem_filter.mpr ⟨p.cycle.data.group_mem hi,four⟩
      have ag := p.cycle.data.high_self hi
      have sub := p.whole q ⟨a,mem_inter.mpr ⟨ax,ag⟩⟩
      obtain ⟨v,vg,lo⟩ := p.low_needed q sub
      have eq := p.cycle.data.group_eq (p.cycle.data.group_mem hi) vg
      have ne : a ≠ v := fun e => disjoint_left.mp StaticCore.high_low (e ▸ hi) lo
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_inter.mpr
        ⟨sub vg,mem_filter.mpr ⟨lo,by rw [eq,four]⟩⟩,mem_erase.mpr ⟨ne,eq.symm ▸ ag⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,four⟩)
  have sz (u) (hu : u ∈ D) : (takes u).card ≤ 3 := by
    have four := (mem_filter.mp (mem_inter.mp hu).2).2
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (group P u).card by omega)
    obtain ⟨Q,q,uq,_⟩ := mem_group.mp ha
    have ug := mem_group.mpr (show ∃ R ∈ P, u ∈ R ∧ u ∈ R from ⟨Q,q,uq,uq⟩)
    rw [show takes u = _ from rfl,card_erase_of_mem ug,four]
  have bound := (card_biUnion_le (s := D) (t := takes)).trans (sum_le_card_nsmul _ _ 3 sz)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left bound _))

theorem six_three : localHighs G S X = 6 ∧ localLows G S X = 3 ∧
    (X ∩ eightLows G S P).card = 2 ∧ (offEight G S P X).card = 0 := by
  classical
  have := p.charged
  have := p.high_bound
  have := p.cycle.data.local_count p.sub.1
  have := p.counts.2.2.2.2
  have := p.ore.order
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (X ∩ eightLows G S P).card by omega)
  obtain ⟨vx,el⟩ := mem_inter.mp hv
  have four := (mem_filter.mp el).2
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (group P v).card by omega)
  obtain ⟨Q,q,vq,_⟩ := mem_group.mp hw
  rw [p.cycle.data.group_eq q vq] at four
  have qe : Q ∈ eights P := mem_filter.mpr ⟨q,four⟩
  have := p.large_order qe (p.whole qe ⟨v,mem_inter.mpr ⟨vx,vq⟩⟩)
  omega

theorem high_four (hi : v ∈ X ∩ highs G S) : (group P v).card = 4 := by
  by_contra ne
  have := card_pos.mpr (show (offEight G S P X).Nonempty from ⟨v,mem_filter.mpr ⟨hi,ne⟩⟩)
  have := p.six_three.2.2.2
  omega

theorem eight_one (hv : v ∈ X ∩ eightLows G S P) : charge G S P v = 1 := by
  have one := p.cycle.data.eight_cost (mem_inter.mp hv).2
  obtain ⟨w,hw,ne⟩ := exists_mem_ne (show 1 < (X ∩ eightLows G S P).card by
    rw [p.six_three.2.2.1];decide) v
  have two := p.cycle.data.eight_cost (mem_inter.mp hw).2
  have sub : ({w,v} : Finset V) ⊆ X := insert_subset (mem_inter.mp hw).1
    (singleton_subset_iff.mpr (mem_inter.mp hv).1)
  have le := sum_le_sum_of_subset (f := charge G S P) sub
  rw [sum_pair ne] at le
  have := p.small
  unfold weight at *
  omega

theorem last_low : ∃ v ∈ X ∩ lowPart G 4 S, group P v = ∅ ∧
    ∀ u ∈ X ∩ lowPart G 4 S, u ≠ v → u ∈ X ∩ eightLows G S P := by
  have size : (X ∩ lowPart G 4 S).card = 3 := p.six_three.2.1
  have sub : X ∩ eightLows G S P ⊆ X ∩ lowPart G 4 S :=
    inter_subset_inter Subset.rfl (filter_subset ..)
  have diff := card_sdiff_of_subset sub
  rw [size,p.six_three.2.2.1] at diff
  obtain ⟨v,eq⟩ := card_eq_one.mp diff
  have k : v ∈ (X ∩ lowPart G 4 S) \ (X ∩ eightLows G S P) := eq.symm ▸ mem_singleton_self _
  obtain ⟨lo,no⟩ := mem_sdiff.mp k
  obtain ⟨vx,low⟩ := mem_inter.mp lo
  refine ⟨v,lo,?_,?_⟩
  · by_contra nonempty
    obtain ⟨w,hw⟩ := ne_empty_iff_nonempty.mp nonempty
    obtain ⟨Q,q,vq,_⟩ := mem_group.mp hw
    obtain ⟨u,uq,hi⟩ := p.cycle.data.contains _ q
    have ne : v ≠ u := fun e => disjoint_left.mp StaticCore.high_low hi (e ▸ low)
    have ux := p.toProjection.closed v lo u (mem_filter.mp hi).1
      (p.cycle.data.clique Q q _ vq _ uq ne)
    have four := p.high_four (mem_inter.mpr ⟨ux,hi⟩)
    rw [p.cycle.data.group_eq q uq] at four
    exact no (mem_inter.mpr ⟨vx,mem_filter.mpr ⟨low,by rw [p.cycle.data.group_eq q vq,four]⟩⟩)
  · intro u hu ne
    by_contra miss
    have := mem_sdiff.mpr ⟨hu,miss⟩
    rw [eq,mem_singleton] at this
    exact ne this

end BK9.V3.Static.BigProjection
