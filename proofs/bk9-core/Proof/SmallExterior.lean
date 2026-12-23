import LowGroups

/-! # XI §1. The exterior component containing ungrouped lows -/

namespace BK9.V3.Static
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q C A : Finset V} {P : Finset (Finset V)} {x y v u : V}

omit [Finite V] [DecidableRel G.Adj] in
theorem exterior_connected (conn : ConnOn (exterior G P) C) : ConnOn G C :=
  fun a ha b hb => Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1.1,h.2⟩) _ _ (conn a ha b hb)

structure Small (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) : Prop extends Static G S P where
  pos : 0 < (smallHighs G S P).card

namespace Small
variable (m : Small G S P)
include m

theorem budget : extras G S P (lowPart G 4 S) ≤ 1 ∧
    rowTotal G S P (lowPart G 4 S) ≤ 2 ∧
    (sevenHighs G S P).card + (eightLows G S P).card ≤ 1 := by
  have h := toCliques m.toStatic
  have := h.account
  have := m.bounds
  have := (m.small_cases m.pos).2
  have := h.small_count
  rw [row_total,inter_eq_right.mpr (show smallRows G S P ⊆ lowPart G 4 S from filter_subset ..)]
  omega

theorem free_exists : (ungrouped S P).Nonempty := by
  have h := toCliques m.toStatic
  have := m.small_cases m.pos
  have := m.order
  have := m.order_split
  have := m.difference
  have := h.low_cover
  have := h.small_count
  exact card_pos.mp (by omega)

theorem one_extra (lo : v ∈ lowPart G 4 S) : extra G S P v ≤ 1 :=
  (extra_le lo).trans m.budget.1

theorem unique_extra (lo : v ∈ lowPart G 4 S) (paid : extra G S P v ≠ 0)
    (ul : u ∈ lowPart G 4 S) (ne : u ≠ v) : extra G S P u = 0 := by
  have le := (extras_mono (insert_subset ul (singleton_subset_iff.mpr lo))).trans m.budget.1
  rw [extras,sum_pair ne] at le
  omega

end Small

structure Main (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (C : Finset V) : Prop extends Small G S P where
  comp : Component (exterior G P) (lowPart G 4 S) C
  meets : (C ∩ ungrouped S P).Nonempty

namespace Main
variable (m : Main G S P C)
include m

omit [Finite V] in
theorem positive (hv : v ∈ C) : 0 < degIn (exterior G P) C v := by
  obtain ⟨u,k⟩ := m.meets
  obtain ⟨uc,free⟩ := mem_inter.mp k
  by_cases eq : v = u
  · subst v
    rw [m.comp.degree uc,external_self free,m.ungrouped_degree free]
    omega
  obtain ⟨a,ha,b,hb,_,e⟩ := exists_crossing m.comp.conn (singleton_subset_iff.mpr hv)
    (singleton_nonempty v) uc (by simpa using Ne.symm eq)
  rw [mem_singleton] at ha
  exact degIn_pos_iff.mpr ⟨b,hb,ha ▸ e⟩

omit [Finite V] in
theorem degree (hv : v ∈ C) : degIn (exterior G P) C v = extra G S P v +
    (if v ∈ smallRows G S P then 1 else 0) + if v ∈ ungrouped S P then 2 else 0 :=
  (m.comp.degree hv).trans ((toCliques m.toStatic).exterior_row (m.comp.sub hv))

theorem nonregular : ¬ ∀ v ∈ C, degIn (exterior G P) C v = 2 := by
  intro reg
  have ext (v) (hv : v ∈ C) (u) (lo : u ∈ lowPart G 4 S) (e : G.Adj v u) :
      (exterior G P).Adj v u := by
    refine ⟨e,?_⟩
    by_cases free : v ∈ ungrouped S P
    · rw [(mem_filter.mp free).2]
      simp
    have k := m.degree hv
    rw [reg _ hv,ite_eq_right free] at k
    have := m.one_extra (m.comp.sub hv)
    have small : v ∈ smallRows G S P := by
      by_contra no
      rw [ite_eq_right no] at k
      omega
    exact (toCliques m.toStatic).small_adj small lo e
  have p : Component G (lowPart G 4 S) C :=
    ⟨m.comp.sub,m.comp.nonempty,exterior_connected m.comp.conn,
      fun v hv u hu e => m.comp.closed v hv u hu (ext v hv u hu e)⟩
  apply m.no_small_cycle m.pos p
  intro v hv
  have same : anchors G C v = anchors (exterior G P) C v := by
    ext u
    rw [mem_anchors,mem_anchors]
    exact ⟨fun h => ⟨h.1,ext v hv u (m.comp.sub h.1) h.2⟩,fun h => ⟨h.1,h.2.1⟩⟩
  rw [degIn,same]
  exact reg _ hv

/-- Without a small low mate of zero excess, only one row could differ
from degree two. Its degree would be one or three, violating parity. -/
theorem leaf : ∃ v ∈ C, v ∈ smallRows G S P ∧ extra G S P v = 0 := by
  by_contra! no
  have ordinary (v) (hv : v ∈ C) (zero : extra G S P v = 0) :
      degIn (exterior G P) C v = 2 := by
    have miss : v ∉ smallRows G S P := fun h => no v hv h zero
    have d := m.degree hv
    rw [zero,ite_eq_right miss] at d
    have := m.positive hv
    split at d <;> omega
  have fail := m.nonregular
  push Not at fail
  obtain ⟨v,hv,ne⟩ := fail
  have paid : extra G S P v ≠ 0 := fun z => ne (ordinary v hv z)
  have others (a) (ha : a ∈ C.erase v) : degIn (exterior G P) C a = 2 := by
    obtain ⟨diff,k⟩ := mem_erase.mp ha
    exact ordinary _ k (m.unique_extra (m.comp.sub hv) paid (m.comp.sub k) diff)
  have sum : degreeSum (exterior G P) C =
      degIn (exterior G P) C v + (C.erase v).card * 2 := by
    rw [degreeSum,← add_sum_erase C _ hv,sum_const_nat others]
  have := potential_eq (exterior G P) C
  have := potential_degreeSum (exterior G P) C
  have := m.one_extra (m.comp.sub hv)
  have d := m.degree hv
  by_cases small : v ∈ smallRows G S P
  · rw [ite_eq_left small,ite_eq_right (small_not_free small)] at d
    omega
  rw [ite_eq_right small] at d
  split at d <;> omega

theorem spent : rowTotal G S P C = 2 := by
  obtain ⟨v,hv,small,zero⟩ := m.leaf
  have le := row_le (G := G) (S := S) (P := P) hv
  rw [rowCost,zero,ite_eq_left small] at le
  have := (toCliques m.toStatic).exterior_even m.comp
  have := (row_mono m.comp.sub).trans m.budget.2.1
  omega

theorem zero_outside (lo : v ∈ lowPart G 4 S) (miss : v ∉ C) :
    extra G S P v = 0 ∧ v ∉ smallRows G S P ∧ v ∉ ungrouped S P := by
  have le := (row_mono (insert_subset lo m.comp.sub)).trans m.budget.2.1
  rw [rowTotal,sum_insert miss,← rowTotal,m.spent,rowCost] at le
  have notsmall : v ∉ smallRows G S P := by
    intro k
    rw [ite_eq_left k] at le
    omega
  refine ⟨by omega,notsmall,?_⟩
  intro free
  obtain ⟨D,p,k⟩ := component_exists (exterior G P) lo
  have other : Main G S P D := ⟨m.toSmall,p,⟨v,mem_inter.mpr ⟨k,free⟩⟩⟩
  have ne : D ≠ C := fun eq => miss (eq ▸ k)
  have sum := (row_mono (union_subset p.sub m.comp.sub)).trans m.budget.2.1
  rw [row_union (p.disjoint m.comp ne),m.spent,other.spent] at sum
  omega

end Main
end BK9.V3.Static
