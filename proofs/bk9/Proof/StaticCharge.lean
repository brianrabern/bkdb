import StaticData

/-! # IX §§2–3. Balancing the exterior high incidences, globally and on a projection -/

namespace BK9.V3
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S X : Finset V} {P : Finset (Finset V)}

namespace Static

def sent (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (X : Finset V) :=
  crossing (exterior G P) (S \ X) (X ∩ highs G S)

def localHighs (G : SimpleGraph V) [DecidableRel G.Adj] (S X : Finset V) :=
  (X ∩ highs G S).card

def localLows (G : SimpleGraph V) [DecidableRel G.Adj] (S X : Finset V) :=
  (X ∩ lowPart G 4 S).card

/-- For the one-edge and two-edge projections each retained low keeps its star. -/
def LowClosed (G : SimpleGraph V) [DecidableRel G.Adj] (S X : Finset V) : Prop :=
  ∀ v ∈ X ∩ lowPart G 4 S, ∀ w ∈ S, G.Adj v w → w ∈ X

end Static

namespace StaticCore
variable (m : StaticCore G S P)
include m

theorem local_partition (sub : X ⊆ S) :
    (X ∩ highs G S) ∪ (X ∩ lowPart G 4 S) = X := by
  rw [← inter_union_distrib_left,m.partition,inter_eq_left.mpr sub]

theorem local_count (sub : X ⊆ S) : localHighs G S X + localLows G S X = X.card := by
  have dis : Disjoint (X ∩ highs G S) (X ∩ lowPart G 4 S) :=
    high_low.mono inter_subset_right inter_subset_right
  rw [localHighs,localLows,← card_union_of_disjoint dis,m.local_partition sub]

theorem high_balance (sub : X ⊆ S) : 2 * localHighs G S X + weight G S P (X ∩ highs G S) =
    crossing (exterior G P) (X ∩ lowPart G 4 S) (X ∩ highs G S) + sent G S P X := by
  have eq (v) (hv : v ∈ X ∩ highs G S) :
      2 + charge G S P v = degIn (exterior G P) (X ∩ lowPart G 4 S) v +
        degIn (exterior G P) (S \ X) v := by
    have hi := (mem_inter.mp hv).2
    have same : anchors (exterior G P) X v = anchors (exterior G P) (X ∩ lowPart G 4 S) v := by
      ext w
      rw [mem_anchors,mem_anchors,mem_inter]
      constructor
      · rintro ⟨h,e⟩
        have lo := (m.high_or_low (sub h)).resolve_left (fun wh => e.2 (m.separate v hi w wh e.1))
        exact ⟨⟨h,lo⟩,e⟩
      · exact fun h => ⟨h.1.1,h.2⟩
    have add := degIn_union (G := exterior G P) (disjoint_sdiff (s := X) (t := S)) v
    rw [union_sdiff_of_subset sub,m.exterior_degree hi] at add
    exact add.trans (congrArg (· + _) (congrArg card same))
  have s := sum_congr rfl eq
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_comm] at s
  exact s

theorem low_balance (closed : LowClosed G S X) :
    crossing (exterior G P) (X ∩ lowPart G 4 S) (X ∩ highs G S) +
      weight G S P (X ∩ lowPart G 4 S) = 2 * localLows G S X := by
  have eq (v) (hv : v ∈ X ∩ lowPart G 4 S) :
      degIn (exterior G P) (X ∩ highs G S) v + charge G S P v = 2 := by
    have same : anchors (exterior G P) (X ∩ highs G S) v = anchors (exterior G P) (highs G S) v := by
      ext w
      rw [mem_anchors,mem_anchors,mem_inter]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h =>
        ⟨⟨closed v hv w (mem_filter.mp h.1).1 h.2.1,h.1⟩,h.2⟩⟩
    rw [degIn,same]
    exact m.low_charge (mem_inter.mp hv).2
  have s := sum_congr rfl eq
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm] at s
  rw [crossing_comm]
  exact s

/-- On any subset retaining the full stars of its old lows, the charge
subtracts exactly the exterior high incidences leaving the subset. -/
theorem local_balance (sub : X ⊆ S) (closed : LowClosed G S X) :
    2 * localLows G S X + sent G S P X = 2 * localHighs G S X + weight G S P X := by
  have dis : Disjoint (X ∩ highs G S) (X ∩ lowPart G 4 S) :=
    high_low.mono inter_subset_right inter_subset_right
  have w : weight G S P X = weight G S P (X ∩ highs G S) + weight G S P (X ∩ lowPart G 4 S) := by
    rw [weight,weight,weight,← sum_union dis,m.local_partition sub]
  have := m.high_balance sub
  have := m.low_balance closed
  omega

theorem total_charge : (weight G S P S : ℤ) = 2 * potential G S := by
  have h := m.local_balance (show S ⊆ S from Subset.rfl) (fun _ _ _ hw _ => hw)
  have allHigh : S ∩ highs G S = highs G S := inter_eq_right.mpr (filter_subset ..)
  have allLow : S ∩ lowPart G 4 S = lowPart G 4 S := inter_eq_right.mpr (filter_subset ..)
  have zero : sent G S P S = 0 := by simp [sent,crossing,degIn,anchors]
  rw [localHighs,localLows,allHigh,allLow,zero] at h
  rw [m.critical.potential_low_high m.cap]
  unfold highs at h
  omega

theorem bounds [Finite V] : 0 ≤ potential G S ∧ potential G S ≤ 2 ∧ weight G S P S ≤ 4 := by
  have := m.total_charge
  have := m.critical.non_ore_bound m.nonOre
  omega

end StaticCore
end BK9.V3
