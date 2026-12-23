import Eight.Count

/-! # A five-clique at degree eight

The degree-eight case of Conjecture 1 of Cranston and Rabern.
See docs/DEGREE_EIGHT.md for the argument.
-/
namespace BK9.Eight

theorem colorable_of_cliqueFree_five {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ 8)
    (hK : G.CliqueFree 5) : G.Colorable 7 := by
  rw [← colOn_univ_iff]
  by_contra h
  obtain ⟨U,_,hc⟩ := exists_crit _ h
  obtain ⟨w⟩ := (show Setup G U from ⟨hc,hΔ,hK⟩).world
  exact w.impossible

theorem colorable_of_cliqueFree_five_finite {V : Type*} [Finite V] (G : SimpleGraph V)
    (hΔ : ∀ v, (G.neighborSet v).ncard ≤ 8) (hK : G.CliqueFree 5) : G.Colorable 7 := by
  classical
  have := Fintype.ofFinite V
  refine colorable_of_cliqueFree_five (G := G) (fun v => ?_) hK
  have h := hΔ v
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card,
    SimpleGraph.card_neighborSet_eq_degree] at h

end BK9.Eight
