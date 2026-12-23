import LargeCount

/-! # IX §4. Completing the two-edge projection and the low-cycle theorem -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] {S C A B X : Finset V} {P : Finset (Finset V)}
variable {x y u v : V}

theorem BigProjection.impossible (p : BigProjection G S P C A B x H X) : False := by
  obtain ⟨v,lo,empty,all⟩ := p.last_low
  have low := (mem_inter.mp lo).2
  have sub : anchors G S v ⊆ anchors (exterior G P) (highs G S) v := by
    intro u hu
    obtain ⟨us,e⟩ := mem_anchors.mp hu
    refine mem_anchors.mpr ⟨?_,e,by rw [empty];simp⟩
    apply (p.cycle.data.high_or_low us).resolve_right
    intro ul
    have ux := p.toProjection.closed v lo u us e
    have a := all u (mem_inter.mpr ⟨ux,ul⟩) e.ne.symm
    have k := p.eight_one a
    have bill := p.cycle.data.low_charge ul
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < receipts G S P u by omega)
    obtain ⟨wh,edge⟩ := mem_anchors.mp hw
    have wne : w ≠ v := fun eq => disjoint_left.mp StaticCore.high_low (eq ▸ wh) low
    have four := (mem_filter.mp (mem_inter.mp a).2).2
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (group P u).card by omega)
    obtain ⟨Q,q,uq,_⟩ := mem_group.mp hb
    have eq := p.cycle.data.group_eq q uq
    rw [eq] at four
    have wn : w ∉ Q := by rw [← eq]; exact edge.2
    have vn : v ∉ Q := by
      intro vq
      have h := p.cycle.data.group_eq q vq
      rw [empty] at h
      exact notMem_empty _ (h.symm ▸ uq)
    have pair : ({w,v} : Finset V) ⊆ anchors G (S \ Q) u :=
      insert_subset (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp wh).1,wn⟩,edge.1⟩)
        (singleton_subset_iff.mpr (mem_anchors.mpr
          ⟨mem_sdiff.mpr ⟨(mem_filter.mp low).1,vn⟩,e.symm⟩))
    have ext : 2 ≤ degIn G (S \ Q) u := by rw [← card_pair wne]; exact card_le_card pair
    have add := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := S)) u
    rw [union_sdiff_of_subset (p.cycle.data.support Q q),(mem_filter.mp ul).2] at add
    have := (p.cycle.data.clique Q q).degIn_add_one uq
    omega
  have le : degIn G S v ≤ 2 := (card_le_card sub).trans (p.cycle.data.low_cap v low)
  rw [(mem_filter.mp low).2] at le
  omega

namespace TwoProjection
variable (p : TwoProjection G S P C A B x H X)
include p

theorem full : X = S \ C := by
  apply Subset.antisymm p.off
  by_contra no
  exact BigProjection.impossible ⟨p,p.cut_large (sdiff_nonempty.mpr no)⟩

theorem triangle : C.card = 3 := by
  have ne : ¬ 8 ≤ cut G S X := fun large => BigProjection.impossible ⟨p,large⟩
  have cut := p.partition_cut
  have two := p.partition_cycle
  have no : rest S C X = ∅ := sdiff_eq_empty_iff_subset.mpr p.full.ge
  rw [no,crossing] at cut
  rw [no] at two
  simp only [crossing,sum_empty] at cut two
  have := p.cycle.odd
  omega

theorem low_potential : potential G S ≤ 1 := by
  classical
  have d (v) (hv : v ∈ C) : (9 - 2 * (degIn G C v : ℤ)) = 5 := by
    rw [p.cycle.regular v hv]
    norm_num
  have val : potential G C = 15 := by
    rw [potential,sum_congr rfl d,sum_const,nsmul_eq_mul,p.triangle]
    norm_num
  have cross : crossing G C X = 6 := by
    have eq := p.partition_cycle
    have no : rest S C X = ∅ := sdiff_eq_empty_iff_subset.mpr p.full.ge
    rw [no,p.triangle] at eq
    simpa [crossing] using eq
  have join := potential_union G p.disjoint_cycle
  have support : C ∪ X = S := by rw [p.full,union_sdiff_of_subset p.cycle.sub]
  rw [support,val,cross] at join
  have eq := removed_potential G H X
  rw [p.two] at eq
  have bounds := p.cycle.data.bounds
  by_contra! high
  have ore := p.critical.ore_of_three (by omega)
  have := ore.potential_five
  omega

end TwoProjection

theorem CycleData.conclusion (p : CycleData G S P C) :
    C.card = 3 ∧ (potential G S ≤ 1 ∨
      ∃ A : Finset V, A.card = 2 ∧ A ⊆ sevenHighs G S P ∧
        ∀ v ∈ C, anchors G (S \ C) v = A) := by
  by_cases single : ∃ A ∈ pairs G S C, ∀ B ∈ pairs G S C, B = A
  · obtain ⟨A,a,same⟩ := single
    obtain ⟨size,seven,rows⟩ := p.common_seven a same
    exact ⟨size,Or.inr ⟨A,p.pair_size a,seven,rows⟩⟩
  obtain ⟨A,B,x,q⟩ := p.choose_pair single
  obtain ⟨H,X,h⟩ := q.project
  exact ⟨h.triangle,Or.inl h.low_potential⟩

theorem CycleData.no_cycle (p : CycleData G S P C) (pot : potential G S = 2)
    (few : (sevenHighs G S P).card < 2) : False := by
  obtain ⟨_,low | ⟨A,n,sub,_⟩⟩ := p.conclusion
  · omega
  exact (not_le.mpr few) (n ▸ card_le_card sub)

omit [Finite V] in
theorem cycle_data (m : Static G S P) (zero : (smallHighs G S P).card = 0)
    (comp : Component G (lowPart G 4 S) C) (reg : ∀ v ∈ C, degIn G C v = 2)
    (free : C ⊆ ungrouped S P) : CycleData G S P C :=
  ⟨m,comp,reg,fun _ => free,fun pos => by omega⟩

end BK9.V3.Static
