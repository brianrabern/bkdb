import TipReduction

/-! # X §3. Counting the components with grouped lows present -/

namespace BK9.V3
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C A B Q : Finset V} {P : Finset (Finset V)} {u v : V}

theorem StaticCore.order (m : StaticCore G S P) : 7 ≤ S.card := by
  by_contra! small
  have cl : CliqueOn G S := by
    intro x hx y hy ne
    by_contra missing
    have eq : anchors G S y = (S.erase x).erase y := by
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨zs,e⟩ := mem_anchors.mp hz
        exact mem_erase.mpr ⟨e.ne.symm,mem_erase.mpr ⟨fun h => missing (h ▸ e.symm),zs⟩⟩
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx]
      exact le_trans (by omega : S.card - 1 - 1 ≤ 4) (m.critical.min_degree hy)
    apply m.critical.undominated hx hy ne
    rw [eq]
    intro z hz
    obtain ⟨zs,e⟩ := mem_anchors.mp hz
    exact mem_erase.mpr ⟨fun h => missing (h ▸ e),mem_erase.mpr ⟨e.ne.symm,zs⟩⟩
  obtain ⟨T,ts,five⟩ := exists_subset_card_eq m.critical.order_ge
  have eq := m.critical.five_eq ts five (fun _ hu _ hv => cl _ (ts hu) _ (ts hv))
  exact m.nonOre (.five (eq ▸ five) cl)

theorem StaticCore.order_split (m : StaticCore G S P) :
    (highs G S).card + (lowPart G 4 S).card = S.card := by
  rw [← card_union_of_disjoint StaticCore.high_low,m.partition]

namespace Static

def excess (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V))
    (C : Finset V) := weight G S P C + crossing G (eightLows G S P) C

theorem excess_mono (sub : A ⊆ B) : excess G S P A ≤ excess G S P B :=
  Nat.add_le_add (weight_mono sub) (sum_le_sum_of_subset sub)

theorem excess_union (dis : Disjoint A B) :
    excess G S P (A ∪ B) = excess G S P A + excess G S P B := by
  rw [excess,weight_union dis,crossing,sum_union dis]
  unfold excess crossing
  omega

namespace Eights
variable (m : Eights G S P)
include m

omit m in
theorem low_position (hv : v ∈ eightLows G S P) : v ∈ S \ ungrouped S P :=
  mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,fun free =>
    disjoint_left.mp low_disjoint free hv⟩

theorem grouped_degree (hv : v ∈ eightLows G S P) :
    1 + degIn G (ungrouped S P) v ≤ charge G S P v := by
  have lo := (mem_filter.mp hv).1
  have d := m.positions (low_position hv)
  rw [(mem_filter.mp lo).2] at d
  have bill := m.low_charge lo
  have q := (m.on_group (low_position hv)).1
  have dis : Disjoint (anchors (exterior G P) (highs G S) v) (anchors G (ungrouped S P) v) :=
    StaticCore.high_low.mono (filter_subset ..) ((filter_subset ..).trans m.ungrouped_low)
  have sub : anchors (exterior G P) (highs G S) v ∪ anchors G (ungrouped S P) v ⊆
      anchors G (S \ group P v) v := by
    apply union_subset
    · intro w hw
      obtain ⟨wh,e⟩ := mem_anchors.mp hw
      exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp wh).1,e.2⟩,e.1⟩
    intro w hw
    obtain ⟨k,e⟩ := mem_anchors.mp hw
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp k).1,ungrouped_out k q⟩,e⟩
  have le := card_le_card sub
  rw [card_union_of_disjoint dis] at le
  change receipts G S P v + degIn G (ungrouped S P) v ≤ degIn G (S \ group P v) v at le
  omega

theorem bound :
    (eightLows G S P).card + excess G S P (ungrouped S P) ≤ weight G S P S := by
  have bill := sum_le_sum (fun v hv => m.grouped_degree hv)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at bill
  change (eightLows G S P).card + crossing G (ungrouped S P) (eightLows G S P) ≤
    weight G S P (eightLows G S P) at bill
  rw [excess,crossing_comm]
  have le := weight_mono (G := G) (S := S) (P := P)
    (show ungrouped S P ∪ eightLows G S P ⊆ S from m.low_split ▸ (filter_subset ..))
  rw [weight_union low_disjoint] at le
  omega

theorem free_degree (hv : v ∈ ungrouped S P) :
    degIn G (ungrouped S P) v + degIn G (eightLows G S P) v = 2 + charge G S P v := by
  rw [← degIn_union low_disjoint,m.low_split,m.ungrouped_degree hv]

theorem even (p : Component G (ungrouped S P) C) : excess G S P C % 2 = 0 := by
  have row (v) (hv : v ∈ C) :
      degIn G C v + degIn G (eightLows G S P) v = 2 + charge G S P v := by
    rw [p.degree hv,m.free_degree (p.sub hv)]
  have eq : degreeSum G C + crossing G (eightLows G S P) C = C.card * 2 + weight G S P C := by
    rw [degreeSum,crossing,← sum_add_distrib,sum_congr rfl row,sum_add_distrib,sum_const,
      smul_eq_mul,weight]
  have := potential_eq G C
  have := potential_degreeSum G C
  unfold excess
  omega

theorem zero (p : Component G (ungrouped S P) C) (zero : excess G S P C = 0) :
    Component G (lowPart G 4 S) C ∧ ∀ v ∈ C, degIn G C v = 2 := by
  have none (v) (hv : v ∈ C) : degIn G (eightLows G S P) v = 0 := by
    have le : degIn G (eightLows G S P) v ≤ crossing G (eightLows G S P) C :=
      single_le_sum (f := degIn G (eightLows G S P)) (fun _ _ => Nat.zero_le _) hv
    unfold excess at zero
    omega
  constructor
  · apply ungrouped_component m.toStaticCore p
    intro v hv w hw e
    rw [← m.low_split] at hw
    exact (mem_union.mp hw).resolve_right (fun k => (Nat.ne_of_gt
      (degIn_pos_iff.mpr ⟨w,k,e⟩)) (none v hv))
  intro v hv
  have := m.free_degree (p.sub hv)
  have := none v hv
  have := weight_le (G := G) (P := P) (S := S) hv
  unfold excess at zero
  rw [p.degree hv]
  omega

variable [Finite V]
theorem positive (pot : potential G S = 2) (p : Component G (ungrouped S P) C) :
    2 ≤ excess G S P C := by
  have even := m.even p
  by_contra! small
  obtain ⟨pc,reg⟩ := m.zero p (by omega)
  exact (cycle_data m.toStatic m.zeros.2 pc reg p.sub).no_cycle pot (by rw [m.zeros.1];decide)

theorem no_four (d : (eightLows G S P).card = 4) : False := by
  have := m.bound
  have := m.total_charge
  have := m.bounds
  have pot : potential G S = 2 := by omega
  have zero : (ungrouped S P).card = 0 := by
    by_contra! ne
    obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    obtain ⟨C,p,_⟩ := component_exists G hu
    have := (m.positive pot p).trans (excess_mono p.sub)
    omega
  have := m.difference
  have := m.low_count
  have := m.order
  have := m.order_split
  omega

theorem connected (pot : potential G S = 2) (d : (eightLows G S P).card = 2) :
    ConnOn G (ungrouped S P) := by
  intro v hv w hw
  obtain ⟨C,p,vc⟩ := component_exists G hv
  obtain ⟨D,q,wd⟩ := component_exists G hw
  by_cases eq : C = D
  · subst D
    exact GallaiForest.Reach.mono (p.conn v vc w wd) p.sub
  have le := (excess_mono (G := G) (P := P) (S := S) (union_subset p.sub q.sub))
  rw [excess_union (p.disjoint q eq)] at le
  have := m.positive pot p
  have := m.positive pot q
  have := m.bound
  have := m.bounds
  omega

theorem two_contacts (pot : potential G S = 2) (d : (eightLows G S P).card = 2) :
    ∃ v ∈ ungrouped S P, degIn G (highs G S) v = 2 := by
  by_contra! no
  have pos (v) (hv : v ∈ ungrouped S P) : 1 ≤ charge G S P v := by
    have h := m.low_charge (m.ungrouped_low hv)
    rw [ungrouped_receipts hv] at h
    have := no v hv
    omega
  have le : (ungrouped S P).card ≤ weight G S P (ungrouped S P) := by
    simpa [weight] using sum_le_sum pos
  have h := m.bound
  unfold excess at h
  have := m.bounds
  have := m.order_split
  have := m.order
  have := m.difference
  have := m.low_count
  omega

end Eights
end Static
end BK9.V3
