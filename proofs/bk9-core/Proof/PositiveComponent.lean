import FourBase

/-! # XI §4. The unique component with positive excess -/

namespace BK9.V3.Static
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q A : Finset V} {P : Finset (Finset V)} {u v x y : V}

namespace Minimum
variable (m : Minimum G S P)
include m

theorem extras_even (p : Component G (lowPart G 4 S) C) : extras G S P C % 2 = 0 := by
  have row (v) (hv : v ∈ C) : degIn (exterior G P) C v = extra G S P v +
      (if v ∈ ungrouped S P then 2 else 0) := by
    have deg : degIn (exterior G P) C v = degIn (exterior G P) (lowPart G 4 S) v := by
      apply congrArg card
      refine Subset.antisymm (filter_subset_filter _ p.sub) ?_
      intro w hw
      obtain ⟨lo,e⟩ := mem_anchors.mp hw
      exact mem_anchors.mpr ⟨p.closed _ hv w lo e.1,e⟩
    have miss : v ∉ smallRows G S P := by
      intro h
      have le := (toCliques m.toStatic).small_count
      have := card_pos.mpr (show (smallRows G S P).Nonempty from ⟨v,h⟩)
      have := m.zero
      omega
    rw [deg,(toCliques m.toStatic).exterior_row (p.sub hv),rowCost,
      ite_eq_right miss,Nat.add_zero]
  have sum : degreeSum (exterior G P) C = extras G S P C +
      (C.filter (· ∈ ungrouped S P)).card * 2 := by
    rw [degreeSum,sum_congr rfl row,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,extras]
  have := potential_eq (exterior G P) C
  have := potential_degreeSum (exterior G P) C
  omega

theorem ungrouped_size (pot : potential G S = 2) :
    3 ≤ (ungrouped S P).card ∧ ((sevenHighs G S P).card = 2 → (sevens P).card = 1 → 7 ≤ (ungrouped S P).card) := by
  have := m.two_base
  have := m.zero
  have := m.positive
  have := m.high_count
  have := m.eight_count
  have := m.four_high
  have := m.difference
  have := m.order_split
  have := m.partitions
  have : (sevens P).card ≤ (sevenHighs G S P).card := m.seven_image ▸ card_image_le
  have := m.four_exists
  by_cases k : (sevenHighs G S P).card = 1 <;> omega

theorem grouped_or_free (lo : v ∈ lowPart G 4 S) :
    v ∈ ungrouped S P ∨ v ∈ eightLows G S P ∨
      ∃ x ∈ sevenHighs G S P, v ∈ mates P x := by
  by_cases free : v ∈ ungrouped S P
  · exact .inl free
  obtain ⟨q,vq⟩ := m.on_group (mem_sdiff.mpr ⟨(mem_filter.mp lo).1,free⟩)
  rcases (toCliques m.toStatic).three_or_four m.zero q with three | four
  · obtain ⟨x,xq,hi⟩ := m.contains _ q
    have ne : v ≠ x := fun eq => disjoint_left.mp StaticCore.high_low (eq.symm ▸ hi) lo
    have k := m.group_eq q xq
    exact .inr (.inr ⟨x,mem_filter.mpr ⟨hi,by rw [k,three]⟩,mem_erase.mpr ⟨ne,k.symm ▸ vq⟩⟩)
  exact .inr (.inl (mem_filter.mpr ⟨lo,four⟩))

theorem few_eight : (eightLows G S P).card ≤ 1 := by
  have := m.positive
  have := m.two_base
  omega

theorem eight_mate (lo : v ∈ eightLows G S P) (uq : u ∈ group P v) (ne : u ≠ v) :
    u ∈ highs G S := by
  obtain ⟨q,_⟩ := m.on_group (Eights.low_position lo)
  apply (m.high_or_low (m.support _ q uq)).resolve_right
  intro low
  exact ne (card_le_one.mp m.few_eight u (mem_filter.mpr ⟨low,by
    rw [m.group_eq q uq,(mem_filter.mp lo).2]⟩) v lo)

end Minimum

structure Positive (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (C : Finset V) : Prop extends Minimum G S P where
  pot : potential G S = 2
  comp : Component G (lowPart G 4 S) C
  spent : extras G S P C = 2

theorem Minimum.component (m : Minimum G S P) (pot : potential G S = 2) :
    ∃ C, Positive G S P C := by
  have eq : extras G S P (lowPart G 4 S) = 2 := by
    have := m.two_base
    have := m.counts
    omega
  obtain ⟨v,hv,non⟩ : ∃ v ∈ lowPart G 4 S, extra G S P v ≠ 0 := by
    by_contra! no
    rw [extras,sum_eq_zero no] at eq
    omega
  obtain ⟨C,p,vc⟩ := component_exists G hv
  have := (extras_mono p.sub).trans eq.le
  have := m.extras_even p
  have := extra_le (G := G) (S := S) (P := P) vc
  exact ⟨C,m,pot,p,by omega⟩

namespace Positive
variable (m : Positive G S P C)
include m

theorem total : extras G S P (lowPart G 4 S) = 2 := by
  have := m.two_base
  have := m.counts
  have := m.pot
  omega

theorem zero_outside (lo : v ∈ lowPart G 4 S) (miss : v ∉ C) : extra G S P v = 0 := by
  have le := (extras_mono (insert_subset lo m.comp.sub)).trans m.total.le
  rw [extras,sum_insert miss,← extras,m.spent] at le
  omega

theorem all_free : ungrouped S P ⊆ C := by
  intro v hv
  by_contra no
  obtain ⟨D,p,vd⟩ := component_exists G (m.ungrouped_low hv)
  have dis := p.disjoint m.comp (fun eq => no (eq ▸ vd))
  have zero (w) (hw : w ∈ D) := m.zero_outside (p.sub hw) (disjoint_left.mp dis hw)
  have sub : D ⊆ ungrouped S P := by
    intro w hw
    have reach := p.conn v vd w hw
    clear hw
    induction reach with
    | refl => exact hv
    | @tail a b _ edge ih =>
      by_contra miss
      have lo := p.sub edge.2
      have pos : b ∈ S \ ungrouped S P := mem_sdiff.mpr ⟨(mem_filter.mp lo).1,miss⟩
      have k : 0 < degIn (exterior G P) (lowPart G 4 S) b :=
        degIn_pos_iff.mpr ⟨a,m.ungrouped_low ih,edge.1.symm,ungrouped_out ih (m.on_group pos).1⟩
      rw [(toCliques m.toStatic).external_low m.zero lo pos,zero _ edge.2] at k
      omega
  exact m.no_zero_component m.pot p sub (sum_eq_zero zero)

theorem free_row (f : Finset V) (small : f.card + 2 < (ungrouped S P).card) :
    ∃ v ∈ ungrouped S P, v ∉ f ∧ degIn G (highs G S) v = 2 := by
  by_contra! no
  have pos (u) (hu : u ∈ ungrouped S P \ f) : 1 ≤ extra G S P u := by
    obtain ⟨k,miss⟩ := mem_sdiff.mp hu
    have eq := m.low_charge (m.ungrouped_low k)
    rw [ungrouped_receipts k,← free_extra k] at eq
    have := no u k miss
    omega
  have le : (ungrouped S P \ f).card ≤ extras G S P (ungrouped S P \ f) := by
    simpa [extras] using sum_le_sum pos
  have := le.trans ((extras_mono (sdiff_subset.trans m.ungrouped_low)).trans m.total.le)
  have := card_sdiff_add_card (ungrouped S P) f
  have := card_le_card (show ungrouped S P ⊆ ungrouped S P ∪ f from subset_union_left)
  omega

theorem any_free_row : ∃ v ∈ ungrouped S P, degIn G (highs G S) v = 2 := by
  obtain ⟨v,hv,_,eq⟩ := m.free_row ∅ (by
    have := (m.ungrouped_size m.pot).1
    rw [card_empty];omega)
  exact ⟨v,hv,eq⟩

end Positive
end BK9.V3.Static
