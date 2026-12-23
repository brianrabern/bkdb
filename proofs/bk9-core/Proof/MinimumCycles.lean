import SevenReduction

/-! # XI §§2–3. Whole low cycles in a minimum static obstruction -/

namespace BK9.V3.Static.Minimum
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C A B : Finset V} {P : Finset (Finset V)} {v x y : V}
variable (m : Minimum G S P)
include m

theorem zero : (smallHighs G S P).card = 0 := by
  by_contra no
  exact m.no_small (Nat.pos_of_ne_zero no)

theorem positive : 0 < (sevenHighs G S P).card := by
  by_contra! no
  exact m.pure_impossible (by omega) m.zero

theorem balance :
    weight G S P S = (sevenHighs G S P).card + (eightLows G S P).card +
      extras G S P (lowPart G 4 S) := by
  have no : (singleHighs G S P).card = 0 := by
    have sub : singleHighs G S P ⊆ smallHighs G S P := by
      intro v hv
      obtain ⟨hi,k⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hi,by omega⟩
    have := (card_le_card sub).trans m.zero.le
    omega
  rw [(toCliques m.toStatic).account,m.zero,no]
  omega

theorem counts :
    ((sevenHighs G S P).card + (eightLows G S P).card = 4 ∧ potential G S = 2 ∧
     extras G S P (lowPart G 4 S) = 0) ∨
    ((sevenHighs G S P).card + (eightLows G S P).card = 2 ∧
     ((potential G S = 1 ∧ extras G S P (lowPart G 4 S) = 0) ∨
      (potential G S = 2 ∧ extras G S P (lowPart G 4 S) = 2))) := by
  have := m.zero
  have := m.positive
  have := m.balance
  have := m.bounds
  have := m.parity
  have := m.total_charge
  omega

theorem four_high : 4 ≤ (highs G S).card := by
  have := m.difference
  have := m.order
  have := m.order_split
  have := m.bounds
  have := m.even_highs
  omega

theorem no_common (p : CycleData G S P C) (size : C.card = 3)
    (two : A.card = 2) (sub : A ⊆ sevenHighs G S P)
    (same : ∀ v ∈ C, anchors G (S \ C) v = A) : False := by
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp two
  have ia : i ∈ A := by simp [eq]
  have ja : j ∈ A := by simp [eq]
  have hi := (mem_filter.mp (sub ia)).1
  have hj := (mem_filter.mp (sub ja)).1
  have ic : i ∉ C := fun h => disjoint_left.mp StaticCore.high_low hi (p.comp.sub h)
  have jc : j ∉ C := fun h => disjoint_left.mp StaticCore.high_low hj (p.comp.sub h)
  have is := (mem_filter.mp hi).1
  have js := (mem_filter.mp hj).1
  have cl := p.triangle_clique size
  have all (z) (hz : z ∈ A) (v) (hv : v ∈ C) : G.Adj z v := by
    rw [← same v hv] at hz
    exact (mem_anchors.mp hz).2.symm
  have no : ¬ G.Adj i j := by
    intro e
    have five : (insert i (insert j C)).card = 5 := by
      rw [card_insert_of_notMem (by simp [ne,ic]),card_insert_of_notMem jc,size]
    have adj (v) (hv : v ∈ insert j C) : G.Adj i v :=
      (mem_insert.mp hv).elim (fun k => k.symm ▸ e) (all i ia v)
    exact p.data.critical.no_high_five (insert_subset is (insert_subset js p.sub))
      five (extend_clique (extend_clique cl (all j ja)) adj)
      (mem_insert_self ..) (mem_filter.mp hi).2.ge
  have low : LowTriangle G S C i j :=
    ⟨size,p.comp.sub,cl,is,js,ne,no,all _ ia,all _ ja⟩
  exact Terminal.impossible ⟨m.toStatic,low,p.ungrouped m.zero,sub ia,sub ja⟩ m

theorem only_one (p : CycleData G S P C) : potential G S = 1 := by
  obtain ⟨size,low | ⟨A,two,sub,same⟩⟩ := p.conclusion
  · have := m.counts
    omega
  exact False.elim (m.no_common p size two sub same)

theorem no_full_contact (p : CycleData G S P C) (hi : v ∈ highs G S) : degIn G C v ≤ 2 := by
  have size := p.conclusion.1
  by_contra! large
  have eq : anchors G C v = C := eq_of_subset_of_card_le (filter_subset ..)
    (by rw [size];exact large)
  have out : v ∈ S \ C := mem_sdiff.mpr ⟨(mem_filter.mp hi).1,
    fun h => disjoint_left.mp StaticCore.high_low hi (p.comp.sub h)⟩
  have every (Q) (q : Q ∈ pairs G S C) : v ∈ Q := by
    obtain ⟨u,hu,rfl⟩ := mem_pairs.mp q
    have hit : u ∈ anchors G C v := eq.symm ▸ hu
    exact mem_anchors.mpr ⟨out,(mem_anchors.mp hit).2.symm⟩
  obtain ⟨A,a⟩ := p.pairs_ne
  have same (B) (b : B ∈ pairs G S C) : B = A := by
    by_contra ne
    exact disjoint_left.mp (p.disjoint_pairs b a ne) (every B b) (every A a)
  obtain ⟨_,sub,rows⟩ := p.common_seven a same
  exact m.no_common p size (p.pair_size a) sub rows

theorem no_zero_component (pot : potential G S = 2) (p : Component G (lowPart G 4 S) C)
    (free : C ⊆ ungrouped S P) (zero : extras G S P C = 0) : False := by
  have reg (v) (hv : v ∈ C) : degIn G C v = 2 := by
    have le := extra_le (G := G) (S := S) (P := P) hv
    rw [free_extra (free hv),zero] at le
    rw [p.degree hv,m.ungrouped_degree (free hv)]
    omega
  have := m.only_one (cycle_data m.toStatic m.zero p reg free)
  omega

end BK9.V3.Static.Minimum
