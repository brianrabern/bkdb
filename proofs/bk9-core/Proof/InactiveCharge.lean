import InactiveData

/-! XII §2. The local charge including both orientations of the cut. -/
namespace BK9.V3.Inactive
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S U Q X : Finset V} {P : Finset (Finset V)} {T : V → Finset V} {q v : V}

abbrev outgoing (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U X : Finset V) :=
  crossing (exterior G P) (S \ X) (X ∩ active G S U)
abbrev entering (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U X : Finset V) :=
  crossing (exterior G P) X (active G S U \ X)

theorem split_crossing (G : SimpleGraph V) [DecidableRel G.Adj] (a : X ⊆ S) (Q : Finset V) :
    crossing G S Q = crossing G X Q + crossing G (S \ X) Q := by
  rw [crossing,crossing,crossing,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset a]

namespace Data
variable (m : Data G S P U T)
include m

theorem ext_degree (a : v ∈ active G S U) :
    degIn (exterior G P) S v = 2 + (4 - (group P v).card) := by
  obtain ⟨q,b⟩ := m.own a
  have star : anchors G (group P v) v = (group P v).erase v := by
    ext u
    rw [mem_anchors,mem_erase]
    exact ⟨fun k => ⟨k.2.ne.symm,k.1⟩,fun k => ⟨k.2,m.star _ q _ b a _ k.2 k.1.symm⟩⟩
  have eq : anchors (exterior G P) S v = anchors G (S \ group P v) v := by
    ext u
    rw [mem_anchors,mem_anchors,mem_sdiff]
    change u ∈ S ∧ G.Adj v u ∧ u ∉ group P v ↔ _
    tauto
  have d := degIn_union (G := G) (disjoint_sdiff (s := group P v) (t := S)) v
  rw [union_sdiff_of_subset (m.support _ q),(mem_filter.mp (mem_sdiff.mp a).1).2,
    degIn,star,card_erase_of_mem b] at d
  rw [degIn,eq]
  have := m.size _ q
  have := card_pos.mpr (show (group P v).Nonempty from ⟨v,b⟩)
  change degIn G (S \ group P v) v = _
  omega

theorem point (hs : v ∈ S) :
    2 + (if v ∈ active G S U then degIn (exterior G P) S v else 0) =
    cost G S P U T v + incoming G S P U v + (if v ∈ labels U T then 1 else 0) +
      (if v ∈ active G S U then 4 else 0) := by
  unfold cost
  by_cases a : v ∈ active G S U
  · have z : incoming G S P U v = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      exact fun u hu e => e.2 (m.separate _ a _ hu e.1)
    simp only [a,m.active_off a,↓reduceIte,m.ext_degree a,z]
    omega
  simp only [a,↓reduceIte]
  split_ifs with l
  · have := m.label_cap l
    omega
  have low := m.low_of hs (fun h => a (mem_sdiff.mpr ⟨h,fun k =>
    l (mem_biUnion.mpr ⟨v,k,mem_insert_self ..⟩)⟩))
  have := m.low_cap _ low
  omega

theorem counts (w : Whole U T X) :
    (X ∩ labels U T).card + 4 * (X ∩ active G S U).card = 4 * localHighs G S X ∧
    (X ∩ active G S U).card + (X ∩ U).card = localHighs G S X ∧
    (X ∩ active G S U).card + 4 * (X ∩ U).card ≤ X.card := by
  have eq : (X ∩ active G S U) ∪ (X ∩ U) = X ∩ highs G S := by
    rw [← inter_union_distrib_left,active,sdiff_union_of_subset m.high]
  have d : Disjoint (X ∩ active G S U) (X ∩ U) :=
    sdiff_disjoint.mono inter_subset_right inter_subset_right
  have n := card_union_of_disjoint d
  rw [eq] at n
  have dis : Disjoint (X ∩ active G S U) (X ∩ labels U T) :=
    disjoint_left.mpr fun _ a b => m.active_off (mem_inter.mp a).2 (mem_inter.mp b).2
  have le := card_le_card (show (X ∩ active G S U) ∪ (X ∩ labels U T) ⊆ X from
    union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint dis,m.whole_card w] at le
  rw [m.whole_card w,localHighs]
  omega

theorem balance (sub : X ⊆ S) (w : Whole U T X) :
    2 * X.card + outgoing G S P U X =
      total G S P U T X + entering G S P U X + 4 * localHighs G S X := by
  have eq := sum_congr rfl (s₁ := X) (fun _ h => m.point (sub h))
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at eq
  have f (A : Finset V) : X.filter (· ∈ A) = X ∩ A := by ext; simp
  rw [f,f] at eq
  have out := split_crossing (exterior G P) sub (X ∩ active G S U)
  have inc := split_crossing (exterior G P)
    (show X ∩ active G S U ⊆ active G S U from inter_subset_right) X
  have diff : active G S U \ (X ∩ active G S U) = active G S U \ X := by ext; simp
  rw [diff,crossing_comm _ (X ∩ active G S U),crossing_comm _ (active G S U \ X)] at inc
  have := (m.counts w).1
  unfold outgoing entering total
  unfold crossing at *
  unfold incoming at eq
  omega

theorem potential_X (sub : X ⊆ S) :
    potential G X = (X.card : ℤ) - 2 * localHighs G S X + 2 * cut G S X := by
  have localTerm (v) (hv : v ∈ X) :
      9 - 2 * (degIn G X v : ℤ) = 1 - (if v ∈ highs G S then 2 else 0) +
        2 * degIn G (S \ X) v := by
    have add := degIn_union (G := G) (disjoint_sdiff (s := X) (t := S)) v
    rw [union_sdiff_of_subset sub] at add
    split
    · rename_i h
      have := (mem_filter.mp h).2
      omega
    · rename_i h
      have := (mem_filter.mp (m.low_of (sub hv) h)).2
      omega
  have f : X.filter (· ∈ highs G S) = X ∩ highs G S := by ext; simp
  rw [potential,sum_congr rfl localTerm,sum_add_distrib,sum_sub_distrib,← sum_filter,
    f,sum_const,sum_const,← mul_sum,cut,crossing,Nat.cast_sum,localHighs]
  simp only [nsmul_eq_mul]
  ring

theorem total_charge : (total G S P U T S : ℤ) = 2 * potential G S := by
  have w : Whole U T S := fun _ h _ b => iff_of_true (m.four_sub h b) (m.sub h)
  have z : active G S U \ S = ∅ :=
    sdiff_eq_empty_iff_subset.mpr (sdiff_subset.trans (filter_subset ..))
  have a := m.balance Subset.rfl w
  have b := m.potential_X (X := S) Subset.rfl
  simp [outgoing,entering,cut,z,crossing,degIn,anchors] at a b
  omega

end Data
end BK9.V3.Inactive
