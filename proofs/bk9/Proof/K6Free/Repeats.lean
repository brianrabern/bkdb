import K6Free.Witness

/-!
# Repeated colours at the mark, and at most two witnesses (v3 note A-021, §2)

In a 5-colouring of `A`, a member `q` of the mark has six neighbours in `A` showing all five
colours, so exactly one colour is repeated, on exactly two neighbours.

* `repeat_unique`: the combinatorial fact, for `k + 1` vertices showing `k` colours.
* `Optimal.image_mark`: all five colours occur at each member of the mark.
* `Optimal.witnesses_same`: two distinct witnesses with a common neighbour `z` on the mark have
  the same colour, are non-adjacent, and are the only repeated neighbours of `z`.
* `Optimal.witness_le_two`: there are no three distinct witnesses.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- If `k + 1` vertices show exactly `k` colours, then any two distinct vertices whose colour is
repeated share that colour, and no third vertex has a repeated colour. -/
theorem repeat_unique {N : Finset V} {c : V → ℕ} {k : ℕ} (hcard : N.card = k + 1)
    (himg : N.image c = range k) {u v : V} (hu : u ∈ N) (hv : v ∈ N) (huv : u ≠ v)
    (hu' : ∃ w ∈ N, w ≠ u ∧ c w = c u) (hv' : ∃ w ∈ N, w ≠ v ∧ c w = c v) :
    c u = c v ∧ ∀ w ∈ N, (∃ x ∈ N, x ≠ w ∧ c x = c w) → w = u ∨ w = v := by
  obtain ⟨u', hu'N, hu'u, hu'c⟩ := hu'
  have himg' : (N.erase u).image c = range k := by
    apply Subset.antisymm
    · rw [← himg]
      exact image_subset_image (erase_subset u N)
    · intro a ha
      rw [← himg] at ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      by_cases h : x = u
      · subst h
        exact mem_image.mpr ⟨u', mem_erase.mpr ⟨hu'u, hu'N⟩, hu'c⟩
      · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨h, hx⟩, rfl⟩
  have hinj : Set.InjOn c (N.erase u) := by
    apply card_image_iff.mp
    rw [himg', card_range, card_erase_of_mem hu, hcard]
    rfl
  have key : ∀ w ∈ N, w ≠ u → (∃ x ∈ N, x ≠ w ∧ c x = c w) → c w = c u := by
    intro w hw hwu ⟨x, hx, hxw, hxc⟩
    by_cases h : x = u
    · subst h
      exact hxc.symm
    · exact absurd (hinj (mem_erase.mpr ⟨h, hx⟩) (mem_erase.mpr ⟨hwu, hw⟩) hxc) hxw
  have hvu : c v = c u := key v hv huv.symm hv'
  refine ⟨hvu.symm, fun w hw hw' => ?_⟩
  by_cases hwu : w = u
  · exact Or.inl hwu
  · right
    have hwc : c w = c u := key w hw hwu hw'
    exact hinj (mem_erase.mpr ⟨hwu, hw⟩) (mem_erase.mpr ⟨huv.symm, hv⟩) (hwc.trans hvu.symm)

theorem anchors_insert_self {S : Finset V} {v : V} : anchors G (insert v S) v = anchors G S v := by
  unfold anchors
  rw [filter_insert]
  simp

/-- If `J` is not `k`-colourable, every `k`-colouring of `J - v` shows all `k` colours on the
neighbours of `v`. -/
theorem image_anchors_eq_range {J : Finset V} {k : ℕ} {v : V} (hJ : ¬ ColOn G J k)
    {c : V → ℕ} (hc1 : ∀ x ∈ J.erase v, c x < k)
    (hc2 : ∀ x ∈ J.erase v, ∀ y ∈ J.erase v, G.Adj x y → c x ≠ c y) :
    (anchors G J v).image c = range k := by
  have hsub : (anchors G J v).image c ⊆ range k := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (hc1 x (mem_erase_of_mem_anchors hx))
  by_contra hne
  have hlt : ((anchors G J v).image c).card < (range k).card :=
    card_lt_card (ssubset_of_subset_of_ne hsub hne)
  obtain ⟨a, ha, hna⟩ := exists_notMem_of_card hlt
  exact hJ (colOn_of_free hc1 hc2 (mem_range.mp ha)
    (fun x hx h => hna (mem_image.mpr ⟨x, hx, h⟩)))

variable [Fintype V] {U A R : Finset V} {y : V}

/-- All five colours occur on the six neighbours in `A` of each member of the mark. -/
theorem Optimal.image_mark (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U y A R) {q : V} (hq : q ∈ markSet G R y) {c : V → ℕ}
    (hc1 : ∀ x ∈ A, c x < 5) (hc2 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c x ≠ c w) :
    (anchors G A q).image c = range 5 := by
  have hqA : q ∉ A := (ho.move_in_mark hU hΔ hK hq).1.notMem_left
  have := image_anchors_eq_range (G := G) (J := insert q A) (v := q) (c := c)
    (ho.mark_not_colOn hU hΔ hK hq)
    (by rw [erase_insert hqA]; exact hc1) (by rw [erase_insert hqA]; exact hc2)
  rwa [anchors_insert_self] at this

/-- **A-021 §2.**  Two distinct witnesses with a common neighbour `z` on the mark have the same
colour in every 5-colouring of `A`, and they are the only neighbours of `z` in `A` whose colour
is repeated at `z`. -/
theorem Optimal.witnesses_same (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p p' z u v : V}
    (hp : p ∈ markSet G R y) (hp' : p' ∈ markSet G R y) (hz : z ∈ markSet G R y)
    (hzp : z ≠ p) (hzp' : z ≠ p') (hu : Witness G U (markSet G R y) p u)
    (hv : Witness G U (markSet G R y) p' v) (huv : u ≠ v) {c : V → ℕ}
    (hc1 : ∀ x ∈ A, c x < 5) (hc2 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c x ≠ c w) :
    c u = c v ∧ ¬ G.Adj u v ∧
      ∀ w ∈ anchors G A z, (∃ x ∈ anchors G A z, x ≠ w ∧ c x = c w) → w = u ∨ w = v := by
  have huA := ho.witness_mem hU hΔ hK hz hzp hu
  have hvA := ho.witness_mem hU hΔ hK hz hzp' hv
  have huN : u ∈ anchors G A z := mem_anchors.mpr ⟨huA, (hu.2.2.2 z hz hzp).symm⟩
  have hvN : v ∈ anchors G A z := mem_anchors.mpr ⟨hvA, (hv.2.2.2 z hz hzp').symm⟩
  have hru := ho.witness_repeats hU hΔ hK hp hz hzp hu hc1 hc2
  have hrv := ho.witness_repeats hU hΔ hK hp' hz hzp' hv hc1 hc2
  obtain ⟨h1, h2⟩ := repeat_unique (N := anchors G A z) (c := c) (k := 5)
    (ho.mark_six hU hΔ hK hz) (ho.image_mark hU hΔ hK hz hc1 hc2) huN hvN huv hru hrv
  exact ⟨h1, fun hadj => hc2 u huA v hvA hadj h1, h2⟩

/-- **A-021 §2.**  There are no three distinct witnesses on one mark. -/
theorem Optimal.witness_le_two (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p₁ p₂ p₃ u₁ u₂ u₃ : V}
    (hp₁ : p₁ ∈ markSet G R y) (hp₂ : p₂ ∈ markSet G R y) (hp₃ : p₃ ∈ markSet G R y)
    (h₁ : Witness G U (markSet G R y) p₁ u₁) (h₂ : Witness G U (markSet G R y) p₂ u₂)
    (h₃ : Witness G U (markSet G R y) p₃ u₃) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    False := by
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  -- a member of the mark other than the three targets
  have hcard : (({p₁, p₂, p₃} : Finset V)).card < (markSet G R y).card := by
    rw [hQ.2]
    exact lt_of_le_of_lt (card_le_three) (by norm_num)
  obtain ⟨z, hz, hzn⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hz1 : z ≠ p₁ := fun h => hzn (by simp [h])
  have hz2 : z ≠ p₂ := fun h => hzn (by simp [h])
  have hz3 : z ≠ p₃ := fun h => hzn (by simp [h])
  obtain ⟨c, hc1, hc2⟩ := ho.1.2.2.2.1
  obtain ⟨-, -, honly⟩ := ho.witnesses_same hU hΔ hK hp₁ hp₂ hz hz1 hz2 h₁ h₂ h12 hc1 hc2
  have hu3A := ho.witness_mem hU hΔ hK hz hz3 h₃
  have hu3N : u₃ ∈ anchors G A z := mem_anchors.mpr ⟨hu3A, (h₃.2.2.2 z hz hz3).symm⟩
  have hr3 := ho.witness_repeats hU hΔ hK hp₃ hz hz3 h₃ hc1 hc2
  obtain ⟨w, hw, hwu, hwc⟩ := hr3
  rcases honly u₃ hu3N ⟨w, hw, hwu, hwc⟩ with h | h
  · exact h13 h.symm
  · exact h23 h.symm

end BK9.K6Free
