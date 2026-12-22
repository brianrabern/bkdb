import ShoreChildren

/-! # Ore decomposition of a 5-critical graph at a separating pair -/

namespace BK9.V3.CriticalOn
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

theorem ordered_shores (h : CriticalOn G S) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (sep : ¬ ConnOn G ((S.erase x).erase y)) :
    ∃ L R, OrderedShores G S L R x y := by
  obtain ⟨L, R, p⟩ := pairShores_of_not_conn hx hy ne sep
  rcases p.order h with a | a
  · exact ⟨L,R,a⟩
  · exact ⟨R,L,a⟩

/-- No maximum degree assumption or finiteness of the ambient type is required. -/
theorem ore_split (h : CriticalOn G S) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (sep : ¬ ConnOn G ((S.erase x).erase y)) :
    ∃ (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V),
      OreJoin G S F A K B x y ∧ CriticalOn F A ∧ CriticalOn K (insert x B) ∧
      A.card < S.card ∧ (insert x B).card < S.card := by
  obtain ⟨L,R,p⟩ := h.ordered_shores hx hy ne sep
  refine ⟨_,_,_,_, p.ore_join h, p.edge_critical h, p.split_critical h,
    card_lt_card p.smaller, ?_⟩
  exact lt_of_le_of_lt (card_le_card (insert_subset_insert x (subset_insert y R)))
    (card_lt_card p.swap.smaller)

end BK9.V3.CriticalOn
