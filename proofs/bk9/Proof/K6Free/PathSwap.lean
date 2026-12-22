import K6Free.TwoWitnesses

/-!
# The extra option (v3 note A-021, §2, fourth paragraph)

`Optimal.common_not_both`: with witnesses `u` against `p` and `v` against `q ≠ p`, a common
neighbour `t` of the mark is not adjacent to both `u` and `v`.  The proof swaps two colours on the
path `u, t, v`.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [Fintype V] {U A R : Finset V} {y : V}

/-- A vertex of `U` outside the mark that is adjacent to a member of the mark lies in `A`. -/
theorem Optimal.mem_left_of_adj (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {z t : V} (hz : z ∈ markSet G R y)
    (ht : t ∈ U) (htQ : t ∉ markSet G R y) (hzt : G.Adj z t) : t ∈ A := by
  rw [← ho.1.union_insert_right] at ht
  rcases mem_union.mp ht with h | h
  · exact h
  · exact absurd (ho.mark_closed hU hΔ hK hz h hzt) htQ

/-- **A-021 §2, the extra option.**  A common neighbour of the mark does not see both witnesses. -/
theorem Optimal.common_not_both (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p q u v t : V}
    (hp : p ∈ markSet G R y) (hq : q ∈ markSet G R y) (hpq : p ≠ q)
    (hu : Witness G U (markSet G R y) p u) (hv : Witness G U (markSet G R y) q v)
    (ht : t ∈ U) (htQ : t ∉ markSet G R y) (htadj : ∀ x ∈ markSet G R y, G.Adj t x) :
    ¬ (G.Adj u t ∧ G.Adj v t) := by
  rintro ⟨hut, hvt⟩
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  have hf := ho.1
  have huv := hu.ne_of_ne hv hp hpq
  obtain ⟨z, hz, hzp, hzq⟩ := ho.exists_third hU hΔ hK p q
  have huA := ho.witness_mem hU hΔ hK hz hzp hu
  have hvA := ho.witness_mem hU hΔ hK hz hzq hv
  have htA := ho.mem_left_of_adj hU hΔ hK hp ht htQ (htadj p hp).symm
  have htu : t ≠ u := (G.ne_of_adj hut).symm
  have htv : t ≠ v := (G.ne_of_adj hvt).symm
  obtain ⟨hu4, hv4⟩ := ho.two_witness_exact hU hΔ hK hp hq hpq hu hv
  obtain ⟨c, hc1, hc2⟩ := hf.2.2.2.1
  obtain ⟨hsame, hnadj, -⟩ := ho.witnesses_same hU hΔ hK hp hq hz hzp hzq hu hv huv hc1 hc2
  have hab : c t ≠ c u := hc2 t htA u huA hut.symm
  -- sizes of the neighbourhoods off the path
  have hNu : ((anchors G A u).erase t).card = 3 := by
    rw [card_erase_of_mem (mem_anchors.mpr ⟨htA, hut⟩)]
    have : (anchors G A u).card = 4 := hu4
    omega
  have hNv : ((anchors G A v).erase t).card = 3 := by
    rw [card_erase_of_mem (mem_anchors.mpr ⟨htA, hvt⟩)]
    have : (anchors G A v).card = 4 := hv4
    omega
  have hNt : (((anchors G A t).erase u).erase v).card ≤ 3 := by
    have hAQ : Disjoint A (markSet G R y) := by
      rw [disjoint_left]
      intro x hxA hxQ
      rcases mem_insert.mp (markSet_subset hxQ) with rfl | h
      · exact hf.notMem_left hxA
      · exact disjoint_left.mp hf.2.2.1 hxA h
    have h4 : 4 ≤ degIn G (markSet G R y) t := by
      have hsub : markSet G R y ⊆ anchors G (markSet G R y) t := fun x hx =>
        mem_anchors.mpr ⟨hx, htadj x hx⟩
      have := card_le_card hsub
      rw [hQ.2] at this
      exact this
    have hsum := degIn_le_degree (G := G) (A ∪ markSet G R y) t
    rw [degIn_union hAQ] at hsum
    have := hΔ t
    have huN : u ∈ anchors G A t := mem_anchors.mpr ⟨huA, hut.symm⟩
    have hvN : v ∈ (anchors G A t).erase u :=
      mem_erase.mpr ⟨huv.symm, mem_anchors.mpr ⟨hvA, hvt.symm⟩⟩
    rw [card_erase_of_mem hvN, card_erase_of_mem huN]
    have : (anchors G A t).card = degIn G A t := rfl
    omega
  -- (ii) the colour of `t` is free at `u` off the path; same at `v`
  have key : ∀ {p' q' u' v' : V}, p' ∈ markSet G R y → q' ∈ markSet G R y → p' ≠ q' →
      Witness G U (markSet G R y) p' u' → Witness G U (markSet G R y) q' v' → u' ∈ A →
      G.Adj u' t → ((anchors G A u').erase t).card = 3 → c t ≠ c u' →
      ∀ w ∈ A, G.Adj u' w → w ≠ t → c w ≠ c t := by
    intro p' q' u' v' hp' hq' hpq' hu' hv' hu'A hu't hcard hab' w hw hu'w hwt hwc
    have huv' := hu'.ne_of_ne hv' hp' hpq'
    obtain ⟨z', hz', hz'p, hz'q⟩ := ho.exists_third hU hΔ hK p' q'
    obtain ⟨hsame', -, -⟩ :=
      ho.witnesses_same hU hΔ hK hp' hq' hz' hz'p hz'q hu' hv' huv' hc1 hc2
    have hlt : (insert (c u') (((anchors G A u').erase t).image c)).card < (range 5).card := by
      rw [card_range]
      have h1 : (((anchors G A u').erase t).image c).card ≤ 3 := hcard ▸ card_image_le
      have h2 := card_insert_le (c u') (((anchors G A u').erase t).image c)
      omega
    obtain ⟨b', hb', hnb'⟩ := exists_notMem_of_card hlt
    have hb'u : b' ≠ c u' := fun h => hnb' (h ▸ mem_insert_self _ _)
    have hb't : b' ≠ c t := by
      intro h
      exact hnb' (mem_insert_of_mem (mem_image.mpr
        ⟨w, mem_erase.mpr ⟨hwt, mem_anchors.mpr ⟨hw, hu'w⟩⟩, hwc.trans h.symm⟩))
    obtain ⟨h1, h2⟩ := update_proper (u := u') hc1 hc2 (mem_range.mp hb') (by
      intro x hx hxc
      by_cases hxt : x = t
      · exact hb't (hxt ▸ hxc).symm
      · exact hnb' (mem_insert_of_mem (mem_image.mpr ⟨x, mem_erase.mpr ⟨hxt, hx⟩, hxc⟩)))
    obtain ⟨hsame'', -, -⟩ :=
      ho.witnesses_same hU hΔ hK hp' hq' hz' hz'p hz'q hu' hv' huv' h1 h2
    rw [Function.update_self, Function.update_of_ne huv'.symm] at hsame''
    exact hb'u (hsame''.trans hsame'.symm)
  have hUo : ∀ w ∈ A, G.Adj u w → w ≠ t → c w ≠ c t :=
    key hp hq hpq hu hv huA hut hNu hab
  have hVo : ∀ w ∈ A, G.Adj v w → w ≠ t → c w ≠ c t :=
    key hq hp hpq.symm hv hu hvA hvt hNv (hsame ▸ hab)
  -- (i) the colour of `u` is free at `t` off the path
  have hTo : ∀ w ∈ A, G.Adj t w → w ≠ u → w ≠ v → c w ≠ c u := by
    intro w hw htw hwu hwv hwc
    have hlt : (insert (c t) ((((anchors G A t).erase u).erase v).image c)).card
        < (range 5).card := by
      rw [card_range]
      have h1 : ((((anchors G A t).erase u).erase v).image c).card ≤ 3 :=
        card_image_le.trans hNt
      have h2 := card_insert_le (c t) ((((anchors G A t).erase u).erase v).image c)
      omega
    obtain ⟨a', ha', hna'⟩ := exists_notMem_of_card hlt
    have ha't : a' ≠ c t := fun h => hna' (h ▸ mem_insert_self _ _)
    have ha'u : a' ≠ c u := by
      intro h
      exact hna' (mem_insert_of_mem (mem_image.mpr
        ⟨w, mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, mem_anchors.mpr ⟨hw, htw⟩⟩⟩,
          hwc.trans h.symm⟩))
    -- recolour `t`, then `u`
    obtain ⟨h1, h2⟩ := update_proper (u := t) hc1 hc2 (mem_range.mp ha') (by
      intro x hx hxc
      by_cases hxu : x = u
      · exact ha'u (hxu ▸ hxc).symm
      · by_cases hxv : x = v
        · exact ha'u ((hxv ▸ hxc).symm.trans hsame.symm)
        · exact hna' (mem_insert_of_mem (mem_image.mpr
            ⟨x, mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hx⟩⟩, hxc⟩)))
    obtain ⟨h3, h4⟩ := update_proper (u := u) (a := c t) h1 h2 (hc1 t htA) (by
      intro x hx
      obtain ⟨hxA, hux⟩ := mem_anchors.mp hx
      by_cases hxt : x = t
      · subst hxt
        rw [Function.update_self]
        exact ha't
      · rw [Function.update_of_ne hxt]
        exact hUo x hxA hux hxt)
    obtain ⟨hsame', -, -⟩ := ho.witnesses_same hU hΔ hK hp hq hz hzp hzq hu hv huv h3 h4
    rw [Function.update_self, Function.update_of_ne huv.symm, Function.update_of_ne htv.symm]
      at hsame'
    exact hab (hsame'.trans hsame.symm)
  -- the swapped colouring
  let c₂ : V → ℕ := fun x => if x = t then c u else if x = u ∨ x = v then c t else c x
  have e_t : c₂ t = c u := by simp [c₂]
  have e_u : c₂ u = c t := by simp [c₂, htu.symm]
  have e_v : c₂ v = c t := by simp [c₂, htv.symm]
  have e_o : ∀ x, x ≠ t → x ≠ u → x ≠ v → c₂ x = c x := fun x h1 h2 h3 => by simp [c₂, h1, h2, h3]
  have h21 : ∀ x ∈ A, c₂ x < 5 := by
    intro x hx
    by_cases h1 : x = t
    · rw [h1, e_t]; exact hc1 u huA
    · by_cases h2 : x = u
      · rw [h2, e_u]; exact hc1 t htA
      · by_cases h3 : x = v
        · rw [h3, e_v]; exact hc1 t htA
        · rw [e_o x h1 h2 h3]; exact hc1 x hx
  have half : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → (x = t ∨ x = u ∨ x = v) → c₂ x ≠ c₂ w := by
    intro x hx w hw hxw hcase
    rcases hcase with rfl | rfl | rfl
    · by_cases h2 : w = u
      · rw [h2, e_t, e_u]; exact hab.symm
      · by_cases h3 : w = v
        · rw [h3, e_t, e_v]; exact hab.symm
        · rw [e_t, e_o w (G.ne_of_adj hxw).symm h2 h3]
          exact (hTo w hw hxw h2 h3).symm
    · by_cases h1 : w = t
      · rw [h1, e_u, e_t]; exact hab
      · by_cases h3 : w = v
        · exact absurd (h3 ▸ hxw) hnadj
        · rw [e_u, e_o w h1 (G.ne_of_adj hxw).symm h3]
          exact (hUo w hw hxw h1).symm
    · by_cases h1 : w = t
      · rw [h1, e_v, e_t]; exact hab
      · by_cases h2 : w = u
        · exact absurd (h2 ▸ hxw).symm hnadj
        · rw [e_v, e_o w h1 h2 (G.ne_of_adj hxw).symm]
          exact (hVo w hw hxw h1).symm
  have h22 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c₂ x ≠ c₂ w := by
    intro x hx w hw hxw
    by_cases hx' : x = t ∨ x = u ∨ x = v
    · exact half x hx w hw hxw hx'
    · by_cases hw' : w = t ∨ w = u ∨ w = v
      · exact (half w hw x hx hxw.symm hw').symm
      · push Not at hx' hw'
        rw [e_o x hx'.1 hx'.2.1 hx'.2.2, e_o w hw'.1 hw'.2.1 hw'.2.2]
        exact hc2 x hx w hw hxw
  -- at `p`, both `t` and `v` have a repeated colour in `c`
  have hvp : G.Adj v p := hv.2.2.2 p hp hpq
  have hvN : v ∈ anchors G A p := mem_anchors.mpr ⟨hvA, hvp.symm⟩
  have htN : t ∈ anchors G A p := mem_anchors.mpr ⟨htA, (htadj p hp).symm⟩
  have hrv := ho.witness_repeats hU hΔ hK hq hp hpq hv hc1 hc2
  obtain ⟨w', hw'N, hw'v, hw'c⟩ := ho.witness_repeats hU hΔ hK hq hp hpq hv h21 h22
  rw [e_v] at hw'c
  have hw't : w' ≠ t := by
    rintro rfl
    rw [e_t] at hw'c
    exact hab hw'c.symm
  have hw'u : w' ≠ u := by
    rintro rfl
    exact hu.2.2.1 (mem_anchors.mp hw'N).2.symm
  rw [e_o w' hw't hw'u hw'v] at hw'c
  have hrt : ∃ w ∈ anchors G A p, w ≠ t ∧ c w = c t := ⟨w', hw'N, hw't, hw'c⟩
  obtain ⟨heq, -⟩ := repeat_unique (N := anchors G A p) (c := c) (k := 5)
    (ho.mark_six hU hΔ hK hp) (ho.image_mark hU hΔ hK hp hc1 hc2) htN hvN htv hrt hrv
  exact hab (heq.trans hsame.symm)

end BK9.K6Free
