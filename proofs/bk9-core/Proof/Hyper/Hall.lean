import Mathlib.Combinatorics.Hall.Basic
import Hyper.Basic

/-!
# Distinct colours from lists (Hall's theorem, from Mathlib)

`clique_sdr`: if every subset `K'` of `K` has at least `|K'|` colours in the union of its lists,
the vertices of `K` can be given distinct colours from their lists.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

theorem clique_sdr {K : Finset V} {L : V → Finset ℕ}
    (hall : ∀ K' ⊆ K, K'.card ≤ (K'.biUnion L).card) :
    ∃ γ : V → ℕ, (∀ u ∈ K, γ u ∈ L u) ∧ Set.InjOn γ K := by
  classical
  have h := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun u : {v // v ∈ K} => L u.1)).mp (by
      intro s
      have hsub : s.map (Function.Embedding.subtype _) ⊆ K := by
        intro v hv
        obtain ⟨u, -, rfl⟩ := mem_map.mp hv
        exact u.2
      have h1 := hall _ hsub
      rw [card_map] at h1
      refine h1.trans (le_of_eq ?_)
      congr 1
      ext a
      simp only [mem_biUnion, mem_map, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨v, ⟨u, hu, rfl⟩, ha⟩
        exact ⟨u, hu, ha⟩
      · rintro ⟨u, hu, ha⟩
        exact ⟨u.1, ⟨u, hu, rfl⟩, ha⟩)
  obtain ⟨f, hinj, hf⟩ := h
  refine ⟨fun v => if hv : v ∈ K then f ⟨v, hv⟩ else 0, ?_, ?_⟩
  · intro u hu
    simp only [hu, dite_true]
    exact hf ⟨u, hu⟩
  · intro a ha b hb hab
    simp only [mem_coe] at ha hb
    simp only [ha, hb, dite_true] at hab
    exact congrArg Subtype.val (hinj hab)

end BK9.Hyper
