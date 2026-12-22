import TightGroups

/-! # XI §2. Excluding the case of four base charges -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q : Finset V} {P : Finset (Finset V)} {v u a : V}

namespace Minimum
variable (m : Minimum G S P)
include m

theorem seven_or_eight (hi : v ∈ highs G S) : v ∈ sevenHighs G S P ∨ v ∈ eightHighs G S P := by
  rcases (toCliques m.toStatic).three_or_four m.zero (m.group_mem hi) with k | k
  · exact .inl (mem_filter.mpr ⟨hi,k⟩)
  exact .inr (mem_filter.mpr ⟨hi,k⟩)

omit [Finite V] in
theorem two_in_group (q : Q ∈ P) (four : Q.card = 4) (v) (hv : v ∈ S \ Q) :
    ¬ (2 ≤ receipts G S P v ∧ anchors (exterior G P) (highs G S) v ⊆ Q) := by
  rintro ⟨n,sub⟩
  have le : receipts G S P v ≤ degIn G Q v :=
    card_le_card (fun _ h => mem_anchors.mpr ⟨sub h,(mem_anchors.mp h).2.1⟩)
  have := m.single _ q four v hv
  omega

end Minimum

namespace Tight
variable (m : Tight G S P) (pot : potential G S = 2)
include m pot

theorem same_eight (q : Q ∈ eights P) (hi : v ∈ eightHighs G S P) : v ∈ Q := by
  have one := (m.four_counts pot).2.2.2.1
  have k := (mem_filter.mp hi).1
  have eq := card_le_one.mp one.le _ (mem_filter.mpr ⟨m.group_mem k,(mem_filter.mp hi).2⟩) Q q
  exact eq ▸ m.high_self k

theorem supplier (lo : v ∈ lowPart G 4 S) :
    ∃ x ∈ sevenHighs G S P, (exterior G P).Adj v x := by
  have ng : v ∉ ungrouped S P := by rw [card_eq_zero.mp (m.outside_empty pot)];simp
  have pos : v ∈ S \ ungrouped S P := mem_sdiff.mpr ⟨(mem_filter.mp lo).1,ng⟩
  obtain ⟨q,vq⟩ := m.on_group pos
  obtain ⟨Q,hq⟩ := card_pos.mp m.four_exists
  by_contra no
  have sub : anchors (exterior G P) (highs G S) v ⊆ Q := by
    intro x hx
    obtain ⟨hi,e⟩ := mem_anchors.mp hx
    exact m.same_eight pot hq ((m.seven_or_eight hi).resolve_left (fun h => no ⟨x,h,e⟩))
  have eq := m.low_charge lo
  rcases (toCliques m.toStatic).three_or_four m.zero q with three | four
  · have zero := ((toCliques m.toStatic).extra_seven lo q vq three).1.trans (m.none lo)
    have off : v ∉ Q := by
      intro hv
      rw [m.group_eq (mem_filter.mp hq).1 hv,(mem_filter.mp hq).2] at three
      omega
    exact m.two_in_group (mem_filter.mp hq).1 (mem_filter.mp hq).2 v
      (mem_sdiff.mpr ⟨(mem_filter.mp lo).1,off⟩) ⟨by omega,sub⟩
  have bill := ((toCliques m.toStatic).extra_eight (mem_filter.mpr ⟨lo,four⟩)).1
  rw [m.none lo] at bill
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < receipts G S P v by omega)
  have one := (m.four_counts pot).2.2.2.1
  have same := card_le_one.mp one.le _ (mem_filter.mpr ⟨q,four⟩) Q hq
  exact (mem_anchors.mp hx).2.2 (same.symm ▸ sub hx)

theorem impossible_two : False := by
  obtain ⟨g,s,_,_,h⟩ := m.four_counts pot
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (eightHighs G S P).card by omega)
  obtain ⟨hi,four⟩ := mem_filter.mp ha
  have inj : Set.InjOn (group P) ↑(sevenHighs G S P) :=
    card_image_iff.mp (by rw [m.seven_image,g,s])
  have diff (x) (hx : x ∈ sevenHighs G S P) : group P x ≠ group P a := by
    intro eq
    have three := (mem_filter.mp hx).2
    rw [eq,four] at three
    omega
  have all : Set.InjOn (group P) ↑(insert a (sevenHighs G S P)) := by
    intro u hu v hv eq
    rcases mem_insert.mp hu with rfl | k <;> rcases mem_insert.mp hv with rfl | j
    · rfl
    · exact (diff _ j eq.symm).elim
    · exact (diff _ k eq).elim
    · exact inj k j eq
  obtain ⟨c,col,same⟩ := m.prescribe_zero (insert_subset hi (filter_subset ..)) all
  apply m.repeat_finish col
  intro v lo
  obtain ⟨y,yh,edge⟩ := m.supplier pot lo
  refine ⟨v,lo,?_,.refl⟩
  have ng : v ∉ ungrouped S P := by rw [card_eq_zero.mp (m.outside_empty pot)];simp
  obtain ⟨q,vq⟩ := m.on_group (mem_sdiff.mpr ⟨(mem_filter.mp lo).1,ng⟩)
  have cy := same y (mem_insert_of_mem yh)
  rcases (toCliques m.toStatic).three_or_four m.zero q with three | k
  · obtain ⟨x,xq,xh⟩ := m.contains _ q
    have sx : x ∈ sevenHighs G S P := mem_filter.mpr ⟨xh,by rw [m.group_eq q xq,three]⟩
    exact m.copies lo xh xq (mem_filter.mp yh).1 edge
      ((same x (mem_insert_of_mem sx)).trans cy.symm)
  exact m.copies lo hi (m.same_eight pot (mem_filter.mpr ⟨q,k⟩) ha) (mem_filter.mp yh).1 edge
    ((same a (mem_insert_self ..)).trans cy.symm)

end Tight

theorem Minimum.two_base (m : Minimum G S P) :
    (sevenHighs G S P).card + (eightLows G S P).card = 2 := by
  rcases m.counts with ⟨_,pot,z⟩ | k
  · exact False.elim (Tight.impossible_two ⟨m,z⟩ pot)
  exact k.1

end BK9.V3.Static
