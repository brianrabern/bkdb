import PureEights

/-! # X §§2–3. Components consisting of ungrouped lows -/

namespace BK9.V3.Static
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C A B X Q : Finset V} {P : Finset (Finset V)} {u v b : V}

theorem Full.free (m : Full G S P) : lowPart G 4 S = ungrouped S P := by
  apply Subset.antisymm _ m.ungrouped_low
  intro v lo
  by_contra no
  obtain ⟨q,vq⟩ := m.on_group (mem_sdiff.mpr ⟨(mem_filter.mp lo).1,no⟩)
  exact disjoint_left.mp StaticCore.high_low (m.all_high _ q vq) lo

theorem Full.none (m : Full G S P) : (eightLows G S P).card = 0 := by
  have := m.low_count
  rw [m.free] at this
  omega

structure FreeComponent (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (C : Finset V) : Prop where
  data : StaticCore G S P
  comp : Component G (lowPart G 4 S) C
  free : C ⊆ ungrouped S P

theorem Full.of_component (m : Full G S P) (p : Component G (lowPart G 4 S) C) :
    FreeComponent G S P C := ⟨m.toStaticCore,p,m.free ▸ p.sub⟩

namespace FreeComponent
variable (p : FreeComponent G S P C)
include p

theorem sub : C ⊆ S := p.comp.sub.trans (filter_subset ..)

theorem degree (hv : v ∈ C) : degIn G C v = 2 + charge G S P v :=
  (p.comp.degree hv).trans (p.data.ungrouped_degree (p.free hv))

theorem even : weight G S P C % 2 = 0 := by
  have sum : degreeSum G C = C.card * 2 + weight G S P C := by
    rw [degreeSum,sum_congr rfl (fun v hv => p.degree hv),sum_add_distrib,sum_const,
      smul_eq_mul,weight]
  have := potential_eq G C
  have := potential_degreeSum G C
  omega

theorem regular_iff : (∀ v ∈ C, degIn G C v = 2) ↔ weight G S P C = 0 := by
  constructor
  · intro reg
    apply sum_eq_zero
    intro v hv
    have := p.degree hv
    have := reg v hv
    omega
  intro zero v hv
  rw [p.degree hv,zero_charge zero hv,Nat.add_zero]

theorem size : 3 ≤ C.card := by
  obtain ⟨v,hv⟩ := p.comp.nonempty
  have := degIn_card (G := G) hv
  have := p.degree hv
  omega

theorem large_clique [Finite V] (cl : CliqueOn G B) (sub : B ⊆ C) (big : 4 ≤ B.card) :
    C = B ∧ B.card = 4 ∧ weight G S P C = 4 := by
  have bound := (weight_mono (sub.trans p.sub)).trans p.data.bounds.2.2
  have pos (v) (hv : v ∈ B) : 1 ≤ charge G S P v := by
    have := cl.degIn_add_one hv
    have := degIn_mono (G := G) sub v
    have := p.degree (sub hv)
    omega
  have le : B.card ≤ weight G S P B := by
    have := sum_le_sum pos
    simpa [weight] using this
  suffices C = B by subst B; exact ⟨rfl,by omega,by omega⟩
  refine Subset.antisymm ?_ sub
  by_contra no
  obtain ⟨u,hu,ub⟩ := not_subset.mp no
  obtain ⟨a,ha,w,hw,wb,e⟩ := exists_crossing p.comp.conn sub (card_pos.mp (by omega)) hu ub
  have strict : 1 < charge G S P a := by
    have lt := degIn_erase_lt (G := G) hw e
    have := degIn_mono (G := G) (subset_erase.mpr ⟨sub,wb⟩) a
    have := cl.degIn_add_one ha
    have := p.degree (sub ha)
    omega
  have more : B.card < weight G S P B := by
    have := sum_lt_sum pos ⟨a,ha,strict⟩
    simpa [weight] using this
  omega

theorem two_cases [Finite V] (conn : TwoConnOn G C) :
    weight G S P C = 0 ∨ (C.card = 4 ∧ weight G S P C = 4) := by
  rcases p.data.critical.low_gallai _ p.comp.sub conn with cl | odd
  · by_cases big : 4 ≤ C.card
    · exact .inr (p.large_clique cl Subset.rfl big).2
    left
    apply p.regular_iff.mp
    intro v hv
    have := cl.degIn_add_one hv
    have := p.size
    omega
  exact .inl (p.regular_iff.mp odd.2.2.2)

theorem leaf [Finite V] (no : ¬ TwoConnOn G C) (endb : EndBlock G C B b) :
    3 ≤ B.card ∧ ∀ v ∈ B, degIn G B v = 2 := by
  rcases endb.clique_or_oddCycle (p.data.critical.low_gallai.mono p.comp.sub) with cl | odd
  · have small : ¬ 4 ≤ B.card := fun big =>
      no (by rw [(p.large_clique cl endb.subset big).1];exact endb.twoConn)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B.erase b).card by
      rw [card_erase_of_mem endb.mem]
      have := endb.two_le
      omega)
    obtain ⟨ne,vb⟩ := mem_erase.mp hv
    have d := p.degree (endb.subset vb)
    rw [endb.degIn_eq vb ne] at d
    have := cl.degIn_add_one vb
    refine ⟨by omega,fun w hw => ?_⟩
    have := cl.degIn_add_one hw
    omega
  exact ⟨odd.2.1,odd.2.2.2⟩

theorem rows [Finite V] (no : ¬ TwoConnOn G C) :
    4 ≤ (C.filter (fun v => charge G S P v = 0)).card := by
  obtain ⟨A,a,B,b,ha,hb,sep⟩ := exists_two_endBlocks p.comp.conn no
  have row {D : Finset V} {d} (endb : EndBlock G C D d) :
      2 ≤ (D.erase d).card ∧ D.erase d ⊆ C.filter (fun v => charge G S P v = 0) := by
    obtain ⟨size,two⟩ := p.leaf no endb
    refine ⟨by rw [card_erase_of_mem endb.mem];omega,?_⟩
    intro v hv
    obtain ⟨ne,k⟩ := mem_erase.mp hv
    have d := p.degree (endb.subset k)
    rw [endb.degIn_eq k ne,two v k] at d
    exact mem_filter.mpr ⟨endb.subset k,by omega⟩
  have dis : Disjoint (A.erase a) (B.erase b) := by
    apply Finset.disjoint_left.mpr
    intro v va vb
    obtain ⟨ane,av⟩ := mem_erase.mp va
    obtain ⟨bne,bv⟩ := mem_erase.mp vb
    exact (sep v av ane v bv bne).1 rfl
  have le := card_le_card (union_subset (row ha).2 (row hb).2)
  rw [card_union_of_disjoint dis] at le
  have := (row ha).1
  have := (row hb).1
  omega

end FreeComponent
end BK9.V3.Static
