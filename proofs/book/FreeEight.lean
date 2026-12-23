import Flow

/-! # A free eight has a spare even before balancing -/

namespace ThreeEdges.Support.Rows
open Finset SimpleGraph
variable {V I L : Type} [DecidableEq V] [DecidableEq I]
    {A : Rows V I L} {s : Sides V} {G : SimpleGraph V} {i : L}

/-- A missing pair occupies two places on the releasing side.
Neither end can be private, since private members are universal. -/
structure Eight (A : Rows V I L) (G : SimpleGraph V) (s : Sides V) (i : L) : Prop where
  size : (A.carrier i).card = 8
  four : (A.carrier i ∩ s (!A.side i)).card = 4
  contained : A.outside s i ⊆ A.carrier i
  universal : ∀ v ∈ A.outside s i, ∀ w ∈ A.carrier i, v ≠ w → G.Adj v w
  missing : ¬ G.IsClique (↑(A.carrier i ∩ s (A.side i) : Finset V))
  anchor : ∃ z, (A.carrier i ∩ s (!A.side i)) \ A.inside s i ⊆ {z}

theorem Eight.supply (h : A.Eight G s i) (dis : Disjoint (s (A.side i)) (s (!A.side i))) :
    (A.outside s i).card ≤ 2 ∧ 3 ≤ (A.inside s i).card := by
  let X := A.carrier i ∩ s (A.side i)
  let Y := A.carrier i ∩ s (!A.side i)
  have cap := card_le_card (show X ∪ Y ⊆ A.carrier i from union_subset inter_subset_left inter_subset_left)
  have xy : Disjoint X Y := dis.mono inter_subset_right inter_subset_right
  have four : Y.card = 4 := h.four
  rw [card_union_of_disjoint xy,h.size,four] at cap
  constructor
  · have two : 1 < (X \ A.outside s i).card := by
      by_contra! small
      apply h.missing
      intro v hv w hw ne
      change v ∈ X at hv
      change w ∈ X at hw
      by_cases a : v ∈ A.outside s i
      · exact h.universal v a w (mem_inter.mp hw).1 ne
      by_cases b : w ∈ A.outside s i
      · exact (h.universal w b v (mem_inter.mp hv).1 ne.symm).symm
      exact (ne (card_le_one.mp small _ (mem_sdiff.mpr ⟨hv,a⟩) _ (mem_sdiff.mpr ⟨hw,b⟩))).elim
    have sub : A.outside s i ⊆ X := subset_inter h.contained (filter_subset ..)
    have := card_sdiff_add_card_eq_card sub
    omega
  obtain ⟨z,anchor⟩ := h.anchor
  have sub : Y ⊆ insert z (A.inside s i) := by
    intro v hv
    by_cases m : v ∈ A.inside s i
    · exact mem_insert_of_mem m
    exact mem_insert.mpr (.inl (mem_singleton.mp (anchor (mem_sdiff.mpr ⟨hv,m⟩))))
  have := (card_le_card sub).trans (card_insert_le ..)
  omega

#print axioms Eight.supply
end ThreeEdges.Support.Rows
