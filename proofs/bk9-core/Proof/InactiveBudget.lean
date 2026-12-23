import InactiveTips

/-! XII §3. Low costs and the parity obstruction at a surviving three. -/
namespace BK9.V3.Inactive
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
variable {S U X Q : Finset V} {P : Finset (Finset V)} {T : V → Finset V} {q a b v u : V}
variable {D : Finset V} {Y : V → V} [DecidableRel H.Adj]
variable {L : Finset V} {x t z : V} {B : Finset V → Finset V} {C : V → Finset V}


theorem cost_three [Finite V] (m : StaticCore G S P) (ha : a ∈ S) (hb : b ∈ S) (hv : v ∈ S)
    (ab : a ≠ b) (av : a ≠ v) (bv : b ≠ v) :
    charge G S P a + charge G S P b + charge G S P v ≤ 4 := by
  have sub : ({a,b,v} : Finset V) ⊆ S := insert_subset ha
    (insert_subset hb (singleton_subset_iff.mpr hv))
  have le := (sum_le_sum_of_subset (f := charge G S P) sub).trans m.bounds.2.2
  rw [sum_insert (by simp [ab,av]),sum_pair bv,← add_assoc] at le
  exact le

theorem non_receipts (m : StaticCore G S P) (lo : v ∈ lowPart G 4 S)
    (sub : Q ⊆ anchors G S v)
    (avoid : ∀ u ∈ Q, u ∈ highs G S → u ∈ group P v) :
    Q.card ≤ 2 + charge G S P v := by
  let A := anchors (exterior G P) (highs G S) v
  have dis : Disjoint Q A := Finset.disjoint_left.mpr fun u h k =>
    (mem_anchors.mp k).2.2 (avoid _ h (mem_anchors.mp k).1)
  have s : A ⊆ anchors G S v := fun _ h => mem_anchors.mpr
    ⟨(mem_filter.mp (mem_anchors.mp h).1).1,(mem_anchors.mp h).2.1⟩
  have le := card_le_card (union_subset sub s)
  rw [card_union_of_disjoint dis] at le
  change Q.card + receipts G S P v ≤ degIn G S v at le
  have := m.low_charge lo
  rw [(mem_filter.mp lo).2] at le
  omega

variable [Finite V]

namespace Final
variable (m : Final G S P U T Y H X)
include m

theorem eight (h : Q ∈ retained P H X) (f : Q.card = 4) : CliqueOn H Q :=
  fun _ a _ b ne => m.old _ (m.position h a) _ (m.position h b)
    (m.eight_complete m.nonOre (mem_filter.mp h).1 f _ a _ b ne)

theorem eight_cost (h : v ∈ eightLows H X (retained P H X)) :
    1 ≤ charge H X (retained P H X) v := by
  obtain ⟨lo,f⟩ := mem_filter.mp h
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (group (retained P H X) v).card by omega)
  obtain ⟨R,r,vr,_⟩ := mem_group.mp hw
  rw [m.core.group_eq r vr] at f
  have s : R.erase v ⊆ anchors H X v := by
    intro u hu
    obtain ⟨ne,k⟩ := mem_erase.mp hu
    exact mem_anchors.mpr ⟨m.position r k,m.eight r f _ vr _ k ne.symm⟩
  have le := non_receipts m.core lo s (fun _ h _ => mem_group.mpr ⟨R,r,vr,(mem_erase.mp h).2⟩)
  rw [card_erase_of_mem vr,f] at le
  omega

theorem parity_budget (hi : x ∈ sevenHighs H X (retained P H X))
    (ltip : t ∈ lowPart H 4 X) (lz : z ∈ lowPart H 4 X) (diff : t ≠ z)
    (nt : t ∉ eightLows H X (retained P H X)) (nz : z ∉ eightLows H X (retained P H X)) :
    charge H X (retained P H X) t + charge H X (retained P H X) z ≤ 2 := by
  let K := retained P H X
  have sub : ({t,z} : Finset V) ∪ eightLows H X K ⊆ lowPart H 4 X :=
    union_subset (insert_subset ltip (singleton_subset_iff.mpr lz)) (filter_subset ..)
  have dis : Disjoint ({t,z} : Finset V) (eightLows H X K) := by simp [K,nt,nz]
  have le := sum_le_sum_of_subset (f := charge H X K) sub
  rw [sum_union dis,sum_pair diff] at le
  have pay := sum_le_sum (fun v h => m.eight_cost (v := v) h)
  rw [sum_const,smul_eq_mul,mul_one] at pay
  have := card_pos.mpr (show (sevenHighs H X K).Nonempty from ⟨x,hi⟩)
  have b := m.core.bounds.2.2
  rw [m.core.charge_split,weight] at b
  have := m.core.parity
  unfold K at *
  omega
end Final

namespace Labelled
variable (p : Labelled G S P U T Y H X B C Q x t L)
include p

omit [Finite V] in
theorem cost_tip (A : Finset V) (s : A ⊆ L) (l : A ⊆ lowPart H 4 X) :
    A.card + 1 ≤ 2 + charge H X (retained P H X) t := by
  have hit : insert x A ⊆ anchors H X t := by
    refine insert_subset (mem_anchors.mpr ⟨(mem_filter.mp p.survives).1,?_⟩)
      (fun _ h => mem_anchors.mpr ⟨p.saved (s h),p.neighbour (s h)⟩)
    have ne : x ≠ t := fun e => disjoint_left.mp StaticCore.high_low p.survives (e ▸ p.tip_low)
    exact (p.core.star _ p.group_mem _ p.xq p.survives _ p.row.member ne).symm
  rw [← card_insert_of_notMem (show x ∉ A from fun h => p.row.off (s h))]
  apply non_receipts p.core p.tip_low hit
  intro u hu hi
  rcases mem_insert.mp hu with rfl | m
  · exact mem_group.mpr ⟨Q,p.group_mem,p.row.member,p.xq⟩
  exact (disjoint_left.mp StaticCore.high_low hi (l m)).elim

theorem all_low : L ⊆ lowPart H 4 X := by
  intro z hz
  by_cases k : z ∈ highs G S
  · obtain ⟨zh,one,other⟩ := p.unmarked_high hz k
    have cost := p.cost_tip (L.erase z) (erase_subset ..)
      (fun _ h => other _ (mem_erase.mp h).2 (mem_erase.mp h).1)
    rw [card_erase_of_mem hz,p.row.size] at cost
    have bound := cost_three p.core (mem_filter.mp p.survives).1 (p.saved hz) p.tx
      (fun eq => p.row.off (eq ▸ hz))
      (fun eq => disjoint_left.mp StaticCore.high_low p.survives (eq ▸ p.tip_low))
      (p.neighbour hz).ne.symm
    rw [charge,ite_eq_left p.survives,p.core.group_eq p.group_mem p.xq,p.three_group,
      charge,ite_eq_left zh,one] at bound
    omega
  exact p.low_survives (p.saved hz) (p.low_of (p.row.mates hz) k)

theorem impossible : False := by
  obtain ⟨z,hz,all⟩ := p.row.whole_mate
  have sub : (insert t L).erase z ⊆ anchors H X z := by
    intro u hu
    obtain ⟨ne,h⟩ := mem_erase.mp hu
    rcases mem_insert.mp h with rfl | k
    · exact mem_anchors.mpr ⟨p.tx,(p.neighbour hz).symm⟩
    exact mem_anchors.mpr ⟨p.saved k,p.old _ (p.saved hz) _ (p.saved k) (all _ k ne.symm)⟩
  have allLow : insert t L ⊆ lowPart H 4 X := insert_subset p.tip_low p.all_low
  have pay := non_receipts p.core (p.all_low hz) sub (fun _ h hi =>
    (disjoint_left.mp StaticCore.high_low hi (allLow (mem_erase.mp h).2)).elim)
  rw [card_erase_of_mem (mem_insert_of_mem hz),card_insert_of_notMem p.out,p.row.size] at pay
  have cost := p.cost_tip L Subset.rfl p.all_low
  rw [p.row.size] at cost
  have hi : x ∈ sevenHighs H X (retained P H X) := mem_filter.mpr ⟨p.survives,
    by rw [p.core.group_eq p.group_mem p.xq,p.three_group]⟩
  have nt : t ∉ eightLows H X (retained P H X) := by
    intro h
    have := (mem_filter.mp h).2
    rw [p.core.group_eq p.group_mem p.row.member,p.three_group] at this
    contradiction
  have nz : z ∉ eightLows H X (retained P H X) := by
    intro h
    have f := (mem_filter.mp h).2
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (group (retained P H X) z).card by omega)
    obtain ⟨R,r,zr,_⟩ := mem_group.mp hu
    rw [p.core.group_eq r zr] at f
    exact disjoint_left.mp (p.row.small _ (mem_filter.mp r).1 f) hz zr
  have := p.parity_budget hi p.tip_low (p.all_low hz) (p.neighbour hz).ne nt nz
  omega

end Labelled
end BK9.V3.Inactive
