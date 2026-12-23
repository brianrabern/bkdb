import StaticParity

/-! # IX §3. Counting the cut and the potential of the old induced graph -/

namespace BK9.V3
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S X R : Finset V} {P : Finset (Finset V)} {v : V}

namespace Static
def cut (G : SimpleGraph V) [DecidableRel G.Adj] (S X : Finset V) :=
  crossing G (S \ X) X

def internal (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V))
    (X : Finset V) := ∑ v ∈ X ∩ highs G S, degIn G (group P v \ X) v

end Static

namespace StaticCore
variable (m : StaticCore G S P)
include m

theorem cut_partition (sub : X ⊆ S) (closed : LowClosed G S X) :
    cut G S X = internal G S P X + sent G S P X := by
  have split (v) (hv : v ∈ X ∩ highs G S) :
      degIn G (S \ X) v = degIn G (group P v \ X) v + degIn (exterior G P) (S \ X) v := by
    have gs := m.support _ (m.group_mem (mem_inter.mp hv).2)
    have part : group P v \ X ⊆ S \ X := sdiff_subset_sdiff gs Subset.rfl
    have d := degIn_union (G := G)
      (disjoint_sdiff (s := group P v \ X) (t := S \ X)) v
    rw [union_sdiff_of_subset part] at d
    rw [d]
    congr 1
    apply congrArg card
    ext u
    rw [mem_anchors,mem_anchors]
    change _ ↔ u ∈ S \ X ∧ G.Adj v u ∧ u ∉ group P v
    simp only [mem_sdiff]
    tauto
  have zero (v) (hv : v ∈ X ∩ lowPart G 4 S) : degIn G (S \ X) v = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro w hw e
    exact (mem_sdiff.mp hw).2 (closed v hv w (mem_sdiff.mp hw).1 e)
  have eq := sum_union (f := degIn G (S \ X))
      (show Disjoint (X ∩ highs G S) (X ∩ lowPart G 4 S) from
        high_low.mono inter_subset_right inter_subset_right)
  rw [m.local_partition sub, sum_congr rfl split,sum_add_distrib,sum_eq_zero zero,add_zero] at eq
  exact eq

theorem induced_potential (sub : X ⊆ S) :
    potential G X = (localLows G S X : ℤ) - localHighs G S X + 2 * cut G S X := by
  have localTerm (v) (_ : v ∈ X) :
      9 - 2 * (degIn G X v : ℤ) = 9 - 2 * (degIn G S v : ℤ) + 2 * degIn G (S \ X) v := by
    have add := degIn_union (G := G) (disjoint_sdiff (s := X) (t := S)) v
    rw [union_sdiff_of_subset sub] at add
    omega
  have neg (v) (hv : v ∈ X ∩ highs G S) : 9 - 2 * (degIn G S v : ℤ) = -1 := by
    rw [(mem_filter.mp (mem_inter.mp hv).2).2]
    norm_num
  have pos (v) (hv : v ∈ X ∩ lowPart G 4 S) : 9 - 2 * (degIn G S v : ℤ) = 1 := by
    rw [(mem_filter.mp (mem_inter.mp hv).2).2]
    norm_num
  have eq := sum_union (f := fun v => 9 - 2 * (degIn G S v : ℤ))
      (show Disjoint (X ∩ highs G S) (X ∩ lowPart G 4 S) from
        high_low.mono inter_subset_right inter_subset_right)
  rw [m.local_partition sub,sum_congr rfl neg,sum_congr rfl pos,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at eq
  rw [potential,sum_congr rfl localTerm,sum_add_distrib,eq,← mul_sum,
    cut,crossing,Nat.cast_sum,localLows,localHighs]
  ring

theorem cut_balance (sub : X ⊆ S) (closed : LowClosed G S X) :
    2 * (localLows G S X : ℤ) - 2 * localHighs G S X =
      (weight G S P X : ℤ) - cut G S X + internal G S P X := by
  have := m.local_balance sub closed
  have := m.cut_partition sub closed
  omega

end StaticCore
end BK9.V3
