import InactiveForced

/-! XII §2. Projected degrees, retention of other labels and the potential bound. -/
namespace BK9.V3.Inactive
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
variable {S U X Q : Finset V} {P : Finset (Finset V)} {T : V → Finset V} {q a b v u : V}

namespace Project
variable (p : Project G S P U T q a b H X)
include p

theorem paid (e : v = a ∨ v = b) : ∃ w ∈ four T q, G.Adj v w := by
  rcases e with rfl | rfl
  · obtain ⟨u,h,g⟩ := p.hit
    exact ⟨u,mem_insert_of_mem h,g⟩
  · obtain ⟨u,h,g⟩ := p.meet
    exact ⟨u,mem_insert_of_mem h,g⟩

variable [DecidableRel H.Adj]

theorem degree (hv : v ∈ X) :
    degIn H X v + degIn G ((S \ four T q) \ X) v ≤ degIn G S v := by
  have d := degIn_union (G := G) (disjoint_sdiff (s := X) (t := S \ four T q)) v
  rw [union_sdiff_of_subset p.away] at d
  have s := degIn_union (G := G) (disjoint_sdiff (s := four T q) (t := S)) v
  rw [union_sdiff_of_subset (p.four_sub p.tip)] at s
  by_cases h : anchors H X v ⊆ anchors G X v
  · have : degIn H X v ≤ degIn G X v := card_le_card h
    omega
  obtain ⟨w,hw,miss⟩ := not_subset.mp h
  have pair (t) (ht : t ∈ anchors H X v) (k : t ∉ anchors G X v) :=
    p.new_edge hv (mem_anchors.mp ht).1 (mem_anchors.mp ht).2
      (fun g => k (mem_anchors.mpr ⟨(mem_anchors.mp ht).1,g⟩))
  have alt := pair w hw miss
  have bound : anchors H X v ⊆ insert w (anchors G X v) := by
    intro t ht
    by_cases k : t ∈ anchors G X v
    · exact mem_insert_of_mem k
    have := pair _ ht k
    exact mem_insert.mpr (.inl (by grind))
  have le : degIn H X v ≤ degIn G X v + 1 := (card_le_card bound).trans (card_insert_le ..)
  have pos : 0 < degIn G (four T q) v := degIn_pos_iff.mpr (p.paid (by tauto))
  omega

theorem maximum (v) (hv : v ∈ X) : degIn H X v ≤ 5 :=
  (Nat.le_add_right ..).trans ((p.degree hv).trans (p.cap _ (p.xs.1 hv)))

omit [DecidableRel H.Adj] in
theorem lost (hv : v ∈ X) : degIn G ((S \ four T q) \ X) v ≤ 1 ∧
    (v ∈ lowPart G 4 S → degIn G ((S \ four T q) \ X) v = 0) := by
  classical
  have := p.degree hv
  have := p.crit.min_degree hv
  have := p.cap _ (p.xs.1 hv)
  exact ⟨by omega,fun h => by have := (mem_filter.mp h).2; omega⟩

omit [DecidableRel H.Adj] in
theorem whole : Whole U T X := by
  intro r hr v hv
  by_cases eq : r = q
  · subst r
    exact iff_of_false (mem_sdiff.mp (p.out hv)).2 (mem_sdiff.mp (p.out (mem_insert_self ..))).2
  have sub : four T r ⊆ S \ four T q := fun _ h =>
    mem_sdiff.mpr ⟨p.four_sub hr h,disjoint_left.mp (p.apart _ hr _ p.tip eq) h⟩
  have fill (w) (hw : w ∈ T r) (wx : w ∈ X) : four T r ⊆ X := by
    intro z hz
    by_contra k
    have d : 0 < degIn G ((S \ four T q) \ X) w := degIn_pos_iff.mpr
      ⟨z,mem_sdiff.mpr ⟨sub hz,k⟩,p.clique _ hr _ (mem_insert_of_mem hw) _ hz
        (fun h => k (h ▸ wx))⟩
    exact (Nat.ne_of_gt d) ((p.lost wx).2 (p.low _ hr hw))
  constructor
  · intro vx
    rcases mem_insert.mp hv with rfl | k
    · exact vx
    exact fill _ k vx (mem_insert_self ..)
  intro rx
  by_cases met : ∃ w ∈ T r, w ∈ X
  · obtain ⟨w,hw,wx⟩ := met
    exact fill _ hw wx hv
  have le : (T r).card ≤ degIn G ((S \ four T q) \ X) r :=
    le_degIn_of_subset (fun w hw => mem_sdiff.mpr ⟨sub (mem_insert_of_mem hw),
      fun k => met ⟨w,hw,k⟩⟩) (fun w => p.sees hr)
  have := (p.lost rx).1
  rw [p.three _ hr] at le
  omega

omit p [DecidableRel H.Adj] in
theorem leave_le : outgoing G S P U X ≤ cut G S X := by
  unfold outgoing cut crossing
  apply le_trans _ (sum_le_sum_of_subset (f := degIn G (S \ X)) (show X ∩ active G S U ⊆ X from inter_subset_left))
  apply sum_le_sum
  intro v _
  apply card_le_card
  intro w h
  exact mem_anchors.mpr ⟨(mem_anchors.mp h).1,(mem_anchors.mp h).2.1⟩

theorem identity :
    4 * (cut G S X : ℤ) - outgoing G S P U X + entering G S P U X +
      total G S P U T X + 8 * removed G H X = 2 * potential H X + 8 := by
  have eq := p.balance p.xs.1 p.whole
  have pot := removed_potential G H X
  rw [p.potential_X p.xs.1,p.fresh.number,card_singleton] at pot
  omega

variable [Finite V]

theorem bounds :
    FiveOreOn H X ∧ cut G S X ≤ 6 ∧ removed G H X = 0 ∧
    4 * cut G S X + entering G S P U X + total G S P U T X = 18 + outgoing G S P U X ∧
    X.card + 2 * cut G S X = 2 * localHighs G S X + 9 := by
  have := p.cut_lower
  have := leave_le (G := G) (P := P) (U := U) (X := X) (S := S)
  have := p.identity
  have ore := p.crit.ore_of_three (by omega)
  have := ore.potential_five
  have pot := removed_potential G H X
  rw [p.potential_X p.xs.1,p.fresh.number,card_singleton] at pot
  exact ⟨ore,by omega,by omega,by omega,by omega⟩

theorem cheap : total G S P U T X ≤ 3 := by
  have := p.bounds
  have := p.cut_lower
  have := leave_le (G := G) (P := P) (U := U) (X := X) (S := S)
  omega

end Project
end BK9.V3.Inactive
