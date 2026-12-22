import LowExtra

/-! # X §5. A grouped low meeting a deficient ungrouped row -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q : Finset V} {P : Finset (Finset V)} {e w v z : V}

structure Doubled (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (e w : V) : Prop extends Cliques G S P where
  free : e ∈ ungrouped S P
  hit : w ∈ eightLows G S P
  edge : G.Adj e w
  few : degIn G (highs G S) e ≤ 1

namespace Doubled
variable (m : Doubled G S P e w)
include m

omit [Finite V] in
theorem positive : 1 ≤ extra G S P e ∧ 1 ≤ extra G S P w := by
  constructor
  · have eq := m.low_charge (m.ungrouped_low m.free)
    rw [ungrouped_receipts m.free] at eq
    rw [free_extra m.free]
    have := m.few
    omega
  rw [← (m.extra_eight m.hit).2]
  have q := (m.on_group (Eights.low_position m.hit)).1
  exact degIn_pos_iff.mpr ⟨e,m.ungrouped_low m.free,m.edge.symm,ungrouped_out m.free q⟩

omit [Finite V] in
theorem pair_sub : ({e,w} : Finset V) ⊆ lowPart G 4 S :=
  insert_subset (m.ungrouped_low m.free) (singleton_subset_iff.mpr (mem_filter.mp m.hit).1)

omit [Finite V] in
theorem pair_weight : extras G S P {e,w} = extra G S P e + extra G S P w := by
  rw [extras,sum_pair m.edge.ne]

theorem counts : (smallHighs G S P).card = 0 ∧
    (sevenHighs G S P).card + (eightLows G S P).card = 2 ∧
    extras G S P (lowPart G 4 S) = 2 := by
  have le := extras_mono (G := G) (S := S) (P := P) m.pair_sub
  rw [m.pair_weight] at le
  have := m.positive
  have := m.bounds
  have := m.account
  have := m.parity
  have := card_pos.mpr (show (eightLows G S P).Nonempty from ⟨w,m.hit⟩)
  omega

theorem exact_charge (lo : v ∈ lowPart G 4 S) :
    extra G S P v = if v = e ∨ v = w then 1 else 0 := by
  have le := extras_mono (G := G) (S := S) (P := P) m.pair_sub
  rw [m.pair_weight] at le
  have := m.positive
  have := m.counts
  split
  · rename_i k
    rcases k with rfl | rfl <;> omega
  rename_i miss
  have no : v ∉ ({e,w} : Finset V) := by simpa using miss
  have b := extras_mono (G := G) (S := S) (P := P) (insert_subset lo m.pair_sub)
  rw [extras,sum_insert no,sum_pair m.edge.ne] at b
  omega

theorem last (lo : v ∈ lowPart G 4 S) (pos : v ∈ S \ ungrouped S P)
    (lz : z ∈ lowPart G 4 S) (edge : (exterior G P).Adj v z) : v = w ∧ z = e := by
  have a := m.external_low m.counts.1 lo pos
  rw [m.exact_charge lo] at a
  have pos' : 0 < degIn (exterior G P) (lowPart G 4 S) v := degIn_pos_iff.mpr ⟨z,lz,edge⟩
  have ve : v ≠ e := fun h => (mem_sdiff.mp pos).2 (h.symm ▸ m.free)
  have vw : v = w := by split at a <;> first | tauto | omega
  subst v
  have one : degIn (exterior G P) (lowPart G 4 S) w ≤ 1 := by split at a <;> omega
  have q := (m.on_group pos).1
  exact ⟨rfl,card_le_one.mp one z (mem_anchors.mpr ⟨lz,edge⟩)
    e (mem_anchors.mpr ⟨m.ungrouped_low m.free,m.edge.symm,ungrouped_out m.free q⟩)⟩

theorem ordinary (hv : v ∈ ungrouped S P) (ne : v ≠ e) :
    charge G S P v = 0 := by
  have diff : v ≠ w := fun h => disjoint_left.mp Eights.low_disjoint (h ▸ hv) m.hit
  rw [← free_extra hv,m.exact_charge (m.ungrouped_low hv),ite_eq_right (not_or.mpr ⟨ne,diff⟩)]

theorem regular : ∀ v ∈ ungrouped S P, degIn G (ungrouped S P) v = 2 := by
  intro v hv
  let D := lowPart G 4 S \ ungrouped S P
  have split := degIn_union (G := G) (disjoint_sdiff (s := ungrouped S P) (t := lowPart G 4 S)) v
  rw [union_sdiff_of_subset m.ungrouped_low,m.ungrouped_degree hv,
      ← free_extra hv,m.exact_charge (m.ungrouped_low hv)] at split
  have only (z) (hz : z ∈ anchors G D v) : z = w ∧ v = e := by
    obtain ⟨k,edge⟩ := mem_anchors.mp hz
    obtain ⟨lo,ng⟩ := mem_sdiff.mp k
    have pos : z ∈ S \ ungrouped S P := mem_sdiff.mpr ⟨(mem_filter.mp lo).1,ng⟩
    exact m.last lo pos (m.ungrouped_low hv) ⟨edge.symm,ungrouped_out hv (m.on_group pos).1⟩
  have vw : v ≠ w := fun h => disjoint_left.mp Eights.low_disjoint (h ▸ hv) m.hit
  by_cases eq : v = e
  · have one : anchors G D v = {w} := by
      refine Subset.antisymm (fun z hz => mem_singleton.mpr (only z hz).1)
        (singleton_subset_iff.mpr ?_)
      exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp m.hit).1,
        disjoint_right.mp Eights.low_disjoint m.hit⟩,eq.symm ▸ m.edge⟩
    have val : degIn G D v = 1 := by rw [degIn,one,card_singleton]
    unfold D at val
    rw [val,ite_eq_left (Or.inl eq)] at split
    omega
  have zero : degIn G D v = 0 := card_eq_zero.mpr
    (filter_eq_empty_iff.mpr (fun z hz a => eq (only z (mem_anchors.mpr ⟨hz,a⟩)).2))
  unfold D at zero
  rw [zero,ite_eq_right (not_or.mpr ⟨eq,vw⟩)] at split
  omega

theorem mixed : (sevenHighs G S P).card = 1 ∧ (eightLows G S P).card = 1 := by
  have := m.counts
  have := card_pos.mpr (show (eightLows G S P).Nonempty from ⟨w,m.hit⟩)
  by_cases zero : (sevenHighs G S P).card = 0
  · exact False.elim ((m.four_group zero m.counts.1).impossible_regular (by omega) m.regular)
  omega

end Doubled
end BK9.V3.Static
