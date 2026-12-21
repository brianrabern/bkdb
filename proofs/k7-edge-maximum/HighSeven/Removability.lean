import HighSeven.Exchanges
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! ## K6Free.PathSwap -/

section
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

end

/-! ## K6Free.Permitted -/

section
/-!
# Permitted departures (v3 note A-021, §2, last paragraphs) and the next mark (§3)

`CommonNbr`, `UniqueCommon` and `Permitted` are statements about the graph and the four-clique
only, so they can be compared between different states.

* `Optimal.exists_permitted_three`: among any three members of the mark one is permitted.
* `Optimal.exists_permitted_two`: with a unique common neighbour, among any two.
* `next_mark`: if `p` is permitted on the mark `Q` of one optimal state and
  `Q' = Q - p + z` (`z ≠ p`) is the mark of another optimal state, then `z` sees `p`, and `p` is
  the only common neighbour of `Q'`.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `t` is a vertex of `U` outside `Q` adjacent to every member of `Q`. -/
def CommonNbr (G : SimpleGraph V) (U Q : Finset V) (t : V) : Prop :=
  t ∈ U ∧ t ∉ Q ∧ ∀ q ∈ Q, G.Adj t q

/-- `Q` has exactly one common neighbour. -/
def UniqueCommon (G : SimpleGraph V) (U Q : Finset V) : Prop :=
  ∃ t, CommonNbr G U Q t ∧ ∀ t', CommonNbr G U Q t' → t' = t

/-- The departure of `p` from `Q` is permitted: no witness against `p`, or the extra option. -/
def Permitted (G : SimpleGraph V) (U Q : Finset V) (p : V) : Prop :=
  p ∈ Q ∧ ((∀ u, ¬ Witness G U Q p u) ∨
    ∃ t q u v, CommonNbr G U Q t ∧ (∀ t', CommonNbr G U Q t' → t' = t) ∧ q ∈ Q ∧ q ≠ p ∧
      Witness G U Q p u ∧ Witness G U Q q v ∧ ¬ G.Adj u t)

variable [Fintype V] {U A R : Finset V} {y : V}

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem exists_witness_of_not_permitted {Q : Finset V} {p : V} (hp : p ∈ Q)
    (h : ¬ Permitted G U Q p) : ∃ u, Witness G U Q p u := by
  by_contra hno
  push Not at hno
  exact h ⟨hp, Or.inl hno⟩

/-- **A-021 §2.**  Among any three members of the mark, one is permitted. -/
theorem Optimal.exists_permitted_three (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {X : Finset V} (hX : X ⊆ markSet G R y)
    (h3 : 3 ≤ X.card) : ∃ p ∈ X, Permitted G U (markSet G R y) p := by
  by_contra hno
  push Not at hno
  obtain ⟨p₁, p₂, p₃, h1, h2, h3, h12, h13, h23⟩ := two_lt_card_iff.mp h3
  obtain ⟨u₁, hu₁⟩ := exists_witness_of_not_permitted (hX h1) (hno p₁ h1)
  obtain ⟨u₂, hu₂⟩ := exists_witness_of_not_permitted (hX h2) (hno p₂ h2)
  obtain ⟨u₃, hu₃⟩ := exists_witness_of_not_permitted (hX h3) (hno p₃ h3)
  exact ho.witness_le_two hU hΔ hK (hX h1) (hX h2) (hX h3) hu₁ hu₂ hu₃
    (hu₁.ne_of_ne hu₂ (hX h1) h12) (hu₁.ne_of_ne hu₃ (hX h1) h13)
    (hu₂.ne_of_ne hu₃ (hX h2) h23)

/-- **A-021 §2.**  If the mark has a unique common neighbour, among any two members one is
permitted. -/
theorem Optimal.exists_permitted_two (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) (huc : UniqueCommon G U (markSet G R y))
    {X : Finset V} (hX : X ⊆ markSet G R y) (h2 : 2 ≤ X.card) :
    ∃ p ∈ X, Permitted G U (markSet G R y) p := by
  by_contra hno
  push Not at hno
  obtain ⟨p₁, p₂, h1, h2, h12⟩ := one_lt_card_iff.mp h2
  obtain ⟨u₁, hu₁⟩ := exists_witness_of_not_permitted (hX h1) (hno p₁ h1)
  obtain ⟨u₂, hu₂⟩ := exists_witness_of_not_permitted (hX h2) (hno p₂ h2)
  obtain ⟨t, ht, htu⟩ := huc
  have ha1 : G.Adj u₁ t := by
    by_contra hna
    exact hno p₁ h1 ⟨hX h1, Or.inr ⟨t, p₂, u₁, u₂, ht, htu, hX h2, h12.symm, hu₁, hu₂, hna⟩⟩
  have ha2 : G.Adj u₂ t := by
    by_contra hna
    exact hno p₂ h2 ⟨hX h2, Or.inr ⟨t, p₁, u₂, u₁, ht, htu, hX h1, h12, hu₂, hu₁, hna⟩⟩
  exact ho.common_not_both hU hΔ hK (hX h1) (hX h2) h12 hu₁ hu₂ ht.1 ht.2.1 ht.2.2 ⟨ha1, ha2⟩

theorem Optimal.exists_permitted (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) :
    ∃ p ∈ markSet G R y, Permitted G U (markSet G R y) p := by
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  exact ho.exists_permitted_three hU hΔ hK Subset.rfl (by rw [hQ.2]; norm_num)

omit [Fintype V] in
theorem Optimal.markSet_subset_univ (ho : Optimal G U y A R) : markSet G R y ⊆ U := by
  intro x hx
  rw [← ho.1.union_insert_right]
  exact mem_union_right _ (markSet_subset hx)

/-- **A-021 §3.**  Let `p` be permitted on the mark `Q` of an optimal state, and let
`Q' = Q - p + z` with `z ≠ p` be the mark of another optimal state.  Then `z` sees `p`, so
`Q ∪ {z}` is a five-clique, and `p` is the unique common neighbour of `Q'`. -/
theorem next_mark (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {A' R' : Finset V} {z p : V} (ho : Optimal G U y A R) (ho' : Optimal G U z A' R')
    (hperm : Permitted G U (markSet G R y) p)
    (hQ' : markSet G R' z = insert z ((markSet G R y).erase p)) (hzp : z ≠ p) :
    G.Adj z p ∧ CommonNbr G U (markSet G R' z) p ∧
      ∀ t', CommonNbr G U (markSet G R' z) t' → t' = p := by
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  obtain ⟨hQc', -⟩ := ho'.mark_clique hU hΔ hK
  have hp : p ∈ markSet G R y := hperm.1
  have hzU : z ∈ U := ho'.1.1
  have hpU : p ∈ U := ho.markSet_subset_univ hp
  have hzQ : z ∉ markSet G R y := by
    intro hz
    have h1 : z ∈ (markSet G R y).erase p := mem_erase.mpr ⟨hzp, hz⟩
    have h2 := hQc'.2
    rw [hQ', insert_eq_of_mem h1, card_erase_of_mem hp, hQ.2] at h2
    omega
  have hsub : ∀ x ∈ markSet G R y, x ≠ p → x ∈ markSet G R' z := fun x hx hxp =>
    hQ' ▸ mem_insert_of_mem (mem_erase.mpr ⟨hxp, hx⟩)
  have hzadj : ∀ x ∈ markSet G R y, x ≠ p → G.Adj z x := fun x hx hxp =>
    hQc'.1 self_mem_markSet (hsub x hx hxp) (fun h => hzQ (h ▸ hx))
  have hpQ' : p ∉ markSet G R' z := by
    rw [hQ', mem_insert]
    rintro (h | h)
    · exact hzp h.symm
    · exact (mem_erase.mp h).1 rfl
  have hmemQ' : ∀ x ∈ markSet G R' z, x = z ∨ (x ∈ markSet G R y ∧ x ≠ p) := by
    intro x hx
    rw [hQ', mem_insert] at hx
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(mem_erase.mp h).2, (mem_erase.mp h).1⟩
  -- `z` sees `p`
  have hadj : G.Adj z p := by
    by_contra hnz
    have hzw : Witness G U (markSet G R y) p z := ⟨hzU, hzQ, hnz, hzadj⟩
    rcases hperm.2 with hno | ⟨t, q, u, v, ht, -, hq, hqp, hu, hv, hut⟩
    · exact hno z hzw
    · have hzu : z = u := by
        by_contra hne
        exact ho.witness_le_two hU hΔ hK hp hq hp hu hv hzw
          (hu.ne_of_ne hv hp hqp.symm) (Ne.symm hne) (hv.ne_of_ne hzw hq hqp)
      subst hzu
      have htz : t ≠ z := by
        rintro rfl
        exact hnz (ht.2.2 p hp)
      have hw1 : Witness G U (markSet G R' z) z p := by
        refine ⟨hpU, hpQ', fun h => hnz h.symm, fun x hx hxz => ?_⟩
        rcases hmemQ' x hx with h | ⟨h1, h2⟩
        · exact absurd h hxz
        · exact hQ.1 hp h1 (Ne.symm h2)
      have hw2 : Witness G U (markSet G R' z) z t := by
        refine ⟨ht.1, ?_, fun h => hut h.symm, fun x hx hxz => ?_⟩
        · intro h
          rcases hmemQ' t h with h' | ⟨h1, -⟩
          · exact htz h'
          · exact ht.2.1 h1
        · rcases hmemQ' x hx with h | ⟨h1, -⟩
          · exact absurd h hxz
          · exact ht.2.2 x h1
      have hpt : p ≠ t := fun h => ht.2.1 (h ▸ hp)
      have hqQ' : q ∈ markSet G R' z := hsub q hq hqp
      have hqz : q ≠ z := fun h => hzQ (h ▸ hq)
      obtain ⟨c, hc1, hc2⟩ := ho'.1.2.2.2.1
      obtain ⟨-, hnadj, -⟩ := ho'.witnesses_same hU hΔ hK self_mem_markSet self_mem_markSet
        hqQ' hqz hqz hw1 hw2 hpt hc1 hc2
      exact hnadj (ht.2.2 p hp).symm
  have hcomm : CommonNbr G U (markSet G R' z) p := by
    refine ⟨hpU, hpQ', fun x hx => ?_⟩
    rcases hmemQ' x hx with rfl | ⟨h1, h2⟩
    · exact hadj.symm
    · exact hQ.1 hp h1 (Ne.symm h2)
  refine ⟨hadj, hcomm, fun t' ht' => ?_⟩
  by_contra hne
  -- `t'` misses `p`, else a six-clique
  have hnadj : ¬ G.Adj t' p := by
    intro hadj'
    refine hK (insert t' (insert p (markSet G R' z))) ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · exact absurd rfl hab
      · exact hadj'
      · exact ht'.2.2 b hb
      · exact hadj'.symm
      · exact absurd rfl hab
      · exact hcomm.2.2 b hb
      · exact (ht'.2.2 a ha).symm
      · exact (hcomm.2.2 a ha).symm
      · exact hQc'.1 ha hb hab
    · rw [card_insert_of_notMem, card_insert_of_notMem hpQ', hQc'.2]
      rw [mem_insert]
      rintro (h | h)
      · exact hne h
      · exact ht'.2.1 h
  have ht'Q : t' ∉ markSet G R y := by
    intro h
    exact ht'.2.1 (hsub t' h hne)
  have ht'w : Witness G U (markSet G R y) p t' :=
    ⟨ht'.1, ht'Q, hnadj, fun x hx hxp => ht'.2.2 x (hsub x hx hxp)⟩
  rcases hperm.2 with hno | ⟨t, q, u, v, ht, htuniq, hq, hqp, hu, hv, hut⟩
  · exact hno t' ht'w
  · have ht'u : t' = u := by
      by_contra hne'
      exact ho.witness_le_two hU hΔ hK hp hq hp hu hv ht'w
        (hu.ne_of_ne hv hp hqp.symm) (Ne.symm hne') (hv.ne_of_ne ht'w hq hqp)
    subst ht'u
    have hzt : z = t := htuniq z ⟨hzU, hzQ, fun x hx => by
      by_cases hxp : x = p
      · exact hxp ▸ hadj
      · exact hzadj x hx hxp⟩
    exact hut (hzt ▸ ht'.2.2 z self_mem_markSet)

end BK9.K6Free

end

/-! ## K6Free.Terminal -/

section
/-!
# States, steps and the tracked triangle (v3 note A-021, §§3–4)

A state is a pair `(J, R)`; `y` is *high* in it if `(y, J - y, R)` is optimal.  A step makes a high
`y` the hole and lets a permitted member `p` of its mark depart into `J`.

`Tracked Q R S` records, for one triangle followed along a walk that began with a departure from
the mark `Q`: the last mark `M` at that triangle, the last departure `p`, the current triangle
`M - p ⊆ R` (a component of `G[R]`), and the support `S ⊇ Q ∪ M`, a clique of order at most five.

* `exists_terminal`: every vertex of a finite digraph reaches a terminal strongly connected set.
* `Tracked.step`, `Tracked.reach`: the invariant survives steps, and a support of order five
  never changes again.
* `tracked_cycle`: after a closed walk through a second state `s₀`, either the support at `s₀` is
  `Q` itself, or it has order five and `Q` has a unique common neighbour.
-/

open Finset Relation

namespace BK9.K6Free

/-- In a finite digraph, every vertex reaches some `b` such that everything reachable from `b`
reaches `b` back. -/
theorem exists_terminal {α : Type*} [Finite α] (r : α → α → Prop) (a : α) :
    ∃ b, ReflTransGen r a b ∧ ∀ c, ReflTransGen r b c → ReflTransGen r c b := by
  classical
  have := Fintype.ofFinite α
  let reach : α → Finset α := fun x => univ.filter (ReflTransGen r x)
  have hmem : ∀ x z, z ∈ reach x ↔ ReflTransGen r x z := fun x z => by simp [reach]
  obtain ⟨b, hb, hmin⟩ := exists_min_image (reach a) (fun b => (reach b).card)
    ⟨a, (hmem a a).mpr ReflTransGen.refl⟩
  refine ⟨b, (hmem a b).mp hb, fun c hbc => ?_⟩
  have hc : c ∈ reach a := (hmem a c).mpr (((hmem a b).mp hb).trans hbc)
  have hsub : reach c ⊆ reach b := fun z hz => (hmem b z).mpr (hbc.trans ((hmem c z).mp hz))
  have heq : reach c = reach b := eq_of_subset_of_card_le hsub (hmin c hc)
  have : b ∈ reach c := heq ▸ (hmem b b).mpr ReflTransGen.refl
  exact (hmem c b).mp this

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `y` is high in the state `(J, R)`. -/
def High (G : SimpleGraph V) [DecidableRel G.Adj] (U J R : Finset V) (y : V) : Prop :=
  y ∈ J ∧ Optimal G U y (J.erase y) R

/-- One step: a high `y` becomes the hole and a permitted `p` of its mark departs into `J`. -/
def Step (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (s s' : Finset V × Finset V) : Prop :=
  ∃ y p, High G U s.1 s.2 y ∧ Permitted G U (markSet G s.2 y) p ∧
    s'.1 = insert p (s.1.erase y) ∧ s'.2 = (insert y s.2).erase p

/-- The invariant for one triangle followed along a walk (see the file header). -/
def Tracked (G : SimpleGraph V) [DecidableRel G.Adj] (U Q R S : Finset V) : Prop :=
  ∃ M p, (∃ y' A' R', Optimal G U y' A' R' ∧ M = markSet G R' y') ∧ Permitted G U M p ∧
    M.erase p ⊆ R ∧ (∀ q ∈ M.erase p, ∀ x ∈ R, G.Adj q x → x ∈ M.erase p) ∧
    G.IsClique (S : Set V) ∧ S.card ≤ 5 ∧ Q ⊆ S ∧ M ⊆ S ∧
    ((S = Q ∧ M = Q) ∨ (S.card = 5 ∧ ∀ t, CommonNbr G U M t ↔ (t ∈ S ∧ t ∉ M)))

variable [Fintype V] {U : Finset V}

/-- After a step the departed vertex is high in the new state. -/
theorem Step.high (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {J R : Finset V} {y p : V} (hy : High G U J R y) (hp : p ∈ markSet G R y) :
    High G U (insert p (J.erase y)) ((insert y R).erase p) p := by
  refine ⟨mem_insert_self _ _, ?_⟩
  have hpn : p ∉ J.erase y := by
    intro h
    rcases mem_insert.mp (markSet_subset hp) with rfl | h'
    · exact (mem_erase.mp h).1 rfl
    · exact disjoint_left.mp hy.2.1.2.2.1 h h'
  rw [erase_insert hpn]
  exact hy.2.move_in_mark hU hΔ hK hp

/-- The triangle left after a departure from a mark, as tracked data. -/
theorem tracked_of_mark (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {A R : Finset V} {y p : V} (ho : Optimal G U y A R)
    (_hp : Permitted G U (markSet G R y) p) :
    (markSet G R y).erase p ⊆ (insert y R).erase p ∧
      ∀ q ∈ (markSet G R y).erase p, ∀ x ∈ (insert y R).erase p, G.Adj q x →
        x ∈ (markSet G R y).erase p := by
  refine ⟨erase_subset_erase p markSet_subset, fun q hq x hx hqx => ?_⟩
  exact mem_erase.mpr ⟨(mem_erase.mp hx).1,
    ho.mark_closed hU hΔ hK (mem_erase.mp hq).2 (mem_erase.mp hx).2 hqx⟩

theorem tracked_base (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {A R : Finset V} {y p : V} (ho : Optimal G U y A R)
    (hp : Permitted G U (markSet G R y) p) :
    Tracked G U (markSet G R y) ((insert y R).erase p) (markSet G R y) := by
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  obtain ⟨h1, h2⟩ := tracked_of_mark hU hΔ hK ho hp
  exact ⟨markSet G R y, p, ⟨y, A, R, ho, rfl⟩, hp, h1, h2, hQ.1, by rw [hQ.2]; norm_num,
    Subset.rfl, Subset.rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- **A-021 §3 as an invariant.**  A step preserves `Tracked`; the support can only grow from the
first mark to a five-clique, and a support of order five never changes. -/
theorem Tracked.step (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {Q R S A₂ : Finset V} {y₂ p₂ : V} (ht : Tracked G U Q R S) (hy : Optimal G U y₂ A₂ R)
    (hp₂ : Permitted G U (markSet G R y₂) p₂) :
    ∃ S', Tracked G U Q ((insert y₂ R).erase p₂) S' ∧ (S.card = 5 → S' = S) := by
  obtain ⟨M, p, ⟨y', A', R', ho', rfl⟩, hperm, hsub, hclosed, hS, hScard, hQS, hMS, halt⟩ := ht
  obtain ⟨hM, -⟩ := ho'.mark_clique hU hΔ hK
  obtain ⟨hQ₂, -⟩ := hy.mark_clique hU hΔ hK
  obtain ⟨hn1, hn2⟩ := tracked_of_mark hU hΔ hK hy hp₂
  have hpM : p ∈ markSet G R' y' := hperm.1
  have hy₂R : y₂ ∉ R := hy.1.notMem_right
  have hΔcard : ((markSet G R' y').erase p).card = 3 := by
    rw [card_erase_of_mem hpM, hM.2]
  have hanch : (anchors G R y₂).card = 3 := (hy.hole_degrees hU hΔ hK).2
  by_cases hvis : anchors G R y₂ = (markSet G R' y').erase p
  · -- a visit to the tracked triangle
    have hQ₂eq : markSet G R y₂ = insert y₂ ((markSet G R' y').erase p) := by
      unfold markSet at hvis ⊢
      rw [hvis]
    have hy₂M : y₂ ∉ markSet G R' y' ∨ y₂ = p := by
      by_cases h : y₂ = p
      · exact Or.inr h
      · exact Or.inl fun hin => hy₂R (hsub (mem_erase.mpr ⟨h, hin⟩))
    by_cases hyp : y₂ = p
    · -- the mark is unchanged
      have hsame : markSet G R y₂ = markSet G R' y' := by
        rw [hQ₂eq, hyp, insert_erase hpM]
      refine ⟨S, ⟨markSet G R y₂, p₂, ⟨y₂, A₂, R, hy, rfl⟩, hp₂, hn1, hn2, hS, hScard, hQS,
        hsame ▸ hMS, ?_⟩, fun _ => rfl⟩
      rw [hsame]
      exact halt
    · -- the mark changes
      have hy₂M' : y₂ ∉ markSet G R' y' := hy₂M.resolve_right hyp
      obtain ⟨hadj, hcomm, huniq⟩ := next_mark hU hΔ hK ho' hy hperm hQ₂eq hyp
      have hy₂adj : ∀ x ∈ markSet G R' y', G.Adj y₂ x := by
        intro x hx
        by_cases hxp : x = p
        · exact hxp ▸ hadj
        · have hx' : x ∈ markSet G R y₂ := hQ₂eq ▸ mem_insert_of_mem (mem_erase.mpr ⟨hxp, hx⟩)
          exact hQ₂.1 self_mem_markSet hx' (fun h => hy₂M' (h ▸ hx))
      have hQ₂sub : ∀ T : Finset V, y₂ ∈ T → markSet G R' y' ⊆ T → markSet G R y₂ ⊆ T := by
        intro T h1 h2 x hx
        rw [hQ₂eq, mem_insert] at hx
        rcases hx with rfl | hx
        · exact h1
        · exact h2 (mem_erase.mp hx).2
      rcases halt with ⟨hSQ, hMQ⟩ | ⟨hS5, hcn⟩
      · -- first change: the support becomes a five-clique
        have hSM : S = markSet G R' y' := hSQ.trans hMQ.symm
        refine ⟨insert y₂ S, ⟨markSet G R y₂, p₂, ⟨y₂, A₂, R, hy, rfl⟩, hp₂, hn1, hn2, ?_, ?_,
          hQS.trans (subset_insert _ _), hQ₂sub _ (mem_insert_self _ _)
            (hMS.trans (subset_insert _ _)), Or.inr ⟨?_, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩⟩,
          fun h5 => ?_⟩
        · intro a ha b hb hab
          simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact absurd rfl hab
          · exact hy₂adj b (hSM ▸ hb)
          · exact (hy₂adj a (hSM ▸ ha)).symm
          · exact hS ha hb hab
        · rw [card_insert_of_notMem (hSM ▸ hy₂M'), hSM, hM.2]
        · rw [card_insert_of_notMem (hSM ▸ hy₂M'), hSM, hM.2]
        · have := huniq t ht
          subst this
          exact ⟨mem_insert_of_mem (hSM ▸ hpM), hcomm.2.1⟩
        · obtain ⟨htS, htQ⟩ := ht
          rw [hQ₂eq, mem_insert, not_or] at htQ
          have htM : t ∈ markSet G R' y' := by
            rcases mem_insert.mp htS with h | h
            · exact absurd h htQ.1
            · exact hSM ▸ h
          have : t = p := by
            by_contra hne
            exact htQ.2 (mem_erase.mpr ⟨hne, htM⟩)
          exact this ▸ hcomm
        · rw [hSM, hM.2] at h5
          omega
      · -- later change: the new high is the fifth vertex of the support
        have hy₂S : y₂ ∈ S := ((hcn y₂).mp ⟨hy.1.1, hy₂M', hy₂adj⟩).1
        have hQ₂S : markSet G R y₂ ⊆ S := hQ₂sub S hy₂S hMS
        refine ⟨S, ⟨markSet G R y₂, p₂, ⟨y₂, A₂, R, hy, rfl⟩, hp₂, hn1, hn2, hS, hScard, hQS,
          hQ₂S, Or.inr ⟨hS5, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩⟩, fun _ => rfl⟩
        · have := huniq t ht
          subst this
          exact ⟨hMS hpM, hcomm.2.1⟩
        · have hcard1 : (S \ markSet G R y₂).card ≤ 1 := by
            rw [card_sdiff_of_subset hQ₂S, hS5, hQ₂.2]
          have htp : t = p := card_le_one.mp hcard1 t (mem_sdiff.mpr ht) p
            (mem_sdiff.mpr ⟨hMS hpM, hcomm.2.1⟩)
          exact htp ▸ hcomm
  · -- not a visit: the new vertex of `R` sees nothing of the tracked triangle
    have hno : ∀ q ∈ (markSet G R' y').erase p, ¬ G.Adj y₂ q := by
      intro q hq hadj
      apply hvis
      symm
      refine eq_of_subset_of_card_le (fun q' hq' => ?_) (by rw [hanch, hΔcard])
      have hqQ₂ : q ∈ markSet G R y₂ :=
        mem_insert_of_mem (mem_anchors.mpr ⟨hsub hq, hadj⟩)
      have hq'Q₂ : q' ∈ markSet G R y₂ := by
        by_cases h : q' = q
        · exact h ▸ hqQ₂
        · exact hy.mark_closed hU hΔ hK hqQ₂ (mem_insert_of_mem (hsub hq'))
            (hM.1 (mem_erase.mp hq).2 (mem_erase.mp hq').2 (Ne.symm h))
      rcases mem_insert.mp hq'Q₂ with h | h
      · exact absurd (h ▸ hsub hq') hy₂R
      · exact h
    have hp₂Δ : p₂ ∉ (markSet G R' y').erase p := by
      intro h
      rcases mem_insert.mp hp₂.1 with h' | h'
      · exact hy₂R (h' ▸ hsub h)
      · exact hno p₂ h (mem_anchors.mp h').2
    refine ⟨S, ⟨markSet G R' y', p, ⟨y', A', R', ho', rfl⟩, hperm, ?_, ?_, hS, hScard, hQS, hMS,
      halt⟩, fun _ => rfl⟩
    · intro x hx
      exact mem_erase.mpr ⟨fun h => hp₂Δ (h ▸ hx), mem_insert_of_mem (hsub hx)⟩
    · intro q hq x hx hqx
      rcases mem_insert.mp (mem_erase.mp hx).2 with rfl | h
      · exact absurd hqx.symm (hno q hq)
      · exact hclosed q hq x h hqx

/-- `Tracked` along a walk. -/
theorem Tracked.reach (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {Q S : Finset V} {s s' : Finset V × Finset V} (ht : Tracked G U Q s.2 S)
    (hw : ReflTransGen (Step G U) s s') :
    ∃ S', Tracked G U Q s'.2 S' ∧ (S.card = 5 → S' = S) := by
  induction hw with
  | refl => exact ⟨S, ht, fun _ => rfl⟩
  | tail _ hstep ih =>
    obtain ⟨S₁, ht₁, h₁⟩ := ih
    obtain ⟨y, p, hy, hp, -, hR⟩ := hstep
    obtain ⟨S₂, ht₂, h₂⟩ := ht₁.step hU hΔ hK hy.2 hp
    refine ⟨S₂, hR ▸ ht₂, fun h5 => ?_⟩
    have := h₁ h5
    rw [h₂ (this ▸ h5), this]

/-- **A-021 §4, the support of one label.**  Start at a state `s` with a high `y` and mark `Q`,
let a permitted `p₀` depart, walk to `s₀` and back to `s`.  Then the tracked support at `s₀` is
`Q` itself, or it has order five and `Q` has a unique common neighbour. -/
theorem tracked_cycle (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {s s₀ : Finset V × Finset V} {y p₀ : V} (hy : High G U s.1 s.2 y)
    (hp₀ : Permitted G U (markSet G s.2 y) p₀)
    (h1 : ReflTransGen (Step G U) (insert p₀ (s.1.erase y), (insert y s.2).erase p₀) s₀)
    (h2 : ReflTransGen (Step G U) s₀ s) :
    ∃ S₀, Tracked G U (markSet G s.2 y) s₀.2 S₀ ∧
      (S₀ = markSet G s.2 y ∨ (S₀.card = 5 ∧ UniqueCommon G U (markSet G s.2 y))) := by
  obtain ⟨hQ, -⟩ := hy.2.mark_clique hU hΔ hK
  obtain ⟨S₀, ht₀, -⟩ := (tracked_base hU hΔ hK hy.2 hp₀).reach hU hΔ hK
    (s := (insert p₀ (s.1.erase y), (insert y s.2).erase p₀)) h1
  refine ⟨S₀, ht₀, ?_⟩
  by_cases h5 : S₀.card = 5
  swap
  · left
    obtain ⟨M, p, -, -, -, -, -, -, -, -, halt⟩ := ht₀
    rcases halt with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h h5
  right
  refine ⟨h5, ?_⟩
  obtain ⟨S₁, ht₁, hmono⟩ := ht₀.reach hU hΔ hK h2
  have hS₁ : S₁ = S₀ := hmono h5
  subst hS₁
  obtain ⟨M, p, ⟨y', A', R', ho', rfl⟩, hperm, hsub, hclosed, hS, -, hQS, hMS, halt⟩ := ht₁
  obtain ⟨hM, -⟩ := ho'.mark_clique hU hΔ hK
  have hpM : p ∈ markSet G R' y' := hperm.1
  have hyR : y ∉ s.2 := hy.2.1.notMem_right
  have hanch : (anchors G s.2 y).card = 3 := (hy.2.hole_degrees hU hΔ hK).2
  have hΔcard : ((markSet G R' y').erase p).card = 3 := by
    rw [card_erase_of_mem hpM, hM.2]
  -- the two triangles inside the support meet
  have hPsub : anchors G s.2 y ⊆ S₁ := fun x hx => hQS (mem_insert_of_mem hx)
  have hDsub : (markSet G R' y').erase p ⊆ S₁ := fun x hx => hMS (mem_erase.mp hx).2
  have hmeet : ((anchors G s.2 y) ∩ ((markSet G R' y').erase p)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (anchors G s.2 y) ((markSet G R' y').erase p) :=
      disjoint_iff_inter_eq_empty.mpr hemp
    have := card_le_card (union_subset hPsub hDsub)
    rw [card_union_of_disjoint hdisj, hanch, hΔcard, h5] at this
    omega
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hxP, hxD⟩ := mem_inter.mp hx
  have hvis : anchors G s.2 y = (markSet G R' y').erase p := by
    symm
    refine eq_of_subset_of_card_le (fun q' hq' => ?_) (by rw [hanch, hΔcard])
    have hq'Q : q' ∈ markSet G s.2 y := by
      by_cases h : q' = x
      · exact h ▸ mem_insert_of_mem hxP
      · exact hy.2.mark_closed hU hΔ hK (mem_insert_of_mem hxP) (mem_insert_of_mem (hsub hq'))
          (hM.1 (mem_erase.mp hxD).2 (mem_erase.mp hq').2 (Ne.symm h))
    rcases mem_insert.mp hq'Q with h | h
    · exact absurd (h ▸ hsub hq') hyR
    · exact h
  have hQeq : markSet G s.2 y = insert y ((markSet G R' y').erase p) := by
    unfold markSet at hvis ⊢
    rw [hvis]
  by_cases hyp : y = p
  · have hsame : markSet G s.2 y = markSet G R' y' := by
      rw [hQeq, hyp, insert_erase hpM]
    rcases halt with ⟨hSQ, -⟩ | ⟨-, hcn⟩
    · rw [hSQ, hQ.2] at h5
      omega
    · rw [hsame]
      have hcard1 : (S₁ \ markSet G R' y').card = 1 := by
        rw [card_sdiff_of_subset hMS, h5, hM.2]
      obtain ⟨t, ht⟩ := card_eq_one.mp hcard1
      have htmem : t ∈ S₁ \ markSet G R' y' := ht ▸ mem_singleton_self t
      refine ⟨t, (hcn t).mpr (mem_sdiff.mp htmem), fun t' ht' => ?_⟩
      have : t' ∈ S₁ \ markSet G R' y' := mem_sdiff.mpr ((hcn t').mp ht')
      rw [ht] at this
      exact mem_singleton.mp this
  · obtain ⟨-, hcomm, huniq⟩ := next_mark hU hΔ hK ho' hy.2 hperm hQeq hyp
    exact ⟨p, hcomm, huniq⟩

end BK9.K6Free

end

/-! ## K6Free.Assembly -/

section
/-!
# The K₆-free chain: what is proved and what is still assumed

The target is v3 note A-021: a graph with `Δ ≤ 9` and no `K₆` is 8-colourable.

`k6free_colorable` derives that statement from two hypotheses, each an exact part of the notes
that is **not yet formalised**:

* `MatchingTheorem G`: note A-020 for ordinary graphs (which rests on A-019 and A-014 §4).
* `ReferenceState G`: note A-021 §§2–4 (witnesses, clique supports, the reference state).

Everything else, namely A-021 §1, is proved in `K6Free.States`.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- The vertices `v` of `J` with `J - v` `k`-colourable. -/
noncomputable def removable (G : SimpleGraph V) (J : Finset V) (k : ℕ) : Finset V :=
  J.filter fun v => ColOn G (J.erase v) k

open Classical in
/-- The *highs* of `J`: removable for five colours, with six neighbours in `J`. -/
noncomputable def highs (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) : Finset V :=
  (removable G J 5).filter fun v => degIn G J v = 6

omit [DecidableRel G.Adj] in
theorem mem_removable {J : Finset V} {k : ℕ} {v : V} :
    v ∈ removable G J k ↔ v ∈ J ∧ ColOn G (J.erase v) k := by
  simp only [removable, mem_filter]

theorem mem_highs {J : Finset V} {v : V} :
    v ∈ highs G J ↔ v ∈ J ∧ ColOn G (J.erase v) 5 ∧ degIn G J v = 6 := by
  simp only [highs, mem_filter, mem_removable, and_assoc]

/-- **Note A-020, for ordinary graphs** (not yet formalised; used as a hypothesis).  If `G[J]` is
not 5-colourable, some vertex is removable, every removable vertex has at most six neighbours in
`J`, and the removable vertices with six neighbours induce a graph of maximum degree at most one,
then `G[J]` contains a `K₆`. -/
def MatchingTheorem (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ J : Finset V, ¬ ColOn G J 5 → (removable G J 5).Nonempty →
    (∀ v ∈ removable G J 5, degIn G J v ≤ 6) →
    (∀ v ∈ highs G J, degIn G (highs G J) v ≤ 1) → ∃ Q ⊆ J, G.IsNClique 6 Q

/-- **Note A-021 §§2–4** (not yet formalised; used as a hypothesis).  For every 8-critical set
that has an optimal state there is an optimal state at which the highs induce a graph of maximum
degree at most one. -/
def ReferenceState (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ U : Finset V, Crit G 8 U → (∃ h A R, Optimal G U h A R) →
    ∃ h A R, Optimal G U h A R ∧
      ∀ v ∈ highs G (insert h A), degIn G (highs G (insert h A)) v ≤ 1

variable [Fintype V] {U A R : Finset V} {h : V}

/-- **A-021 §1, last step.**  Given the matching theorem, at every optimal state some high has at
least two high neighbours. -/
theorem Optimal.exists_high_two (hM : MatchingTheorem G) (hU : Crit G 8 U)
    (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) (ho : Optimal G U h A R) :
    ∃ y ∈ highs G (insert h A), 2 ≤ degIn G (highs G (insert h A)) y := by
  by_contra hno
  push Not at hno
  obtain ⟨Q, -, hQ⟩ := hM (insert h A) (ho.1.not_colOn_left hU)
    ⟨h, mem_removable.mpr ⟨mem_insert_self h A, by
      rw [erase_insert ho.1.notMem_left]; exact ho.1.2.2.2.1⟩⟩
    (fun v hv => by
      obtain ⟨hvJ, hvc⟩ := mem_removable.mp hv
      rcases ho.removable_degree hU hΔ hK hvJ hvc with h5 | h6 <;> omega)
    (fun v hv => by have := hno v hv; omega)
  exact hK Q hQ

/-- A high of an optimal state is the hole of an optimal state with the same `R`, so it has its
own mark there. -/
theorem Optimal.high_mark (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U h A R) {y : V} (hy : y ∈ highs G (insert h A)) :
    Optimal G U y ((insert h A).erase y) R ∧
      ∃ Q ⊆ insert y R, y ∈ Q ∧ G.IsNClique 4 Q ∧ ∀ v ∈ Q, degIn G (insert y R) v = 3 := by
  obtain ⟨hyJ, hyc, hy6⟩ := mem_highs.mp hy
  have ho' := ho.of_high hU hΔ hK hyJ hyc hy6
  exact ⟨ho', ho'.mark hU hΔ hK⟩

/-- **The K₆-free theorem, relative to the two unformalised parts.**  A finite graph with maximum
degree at most nine and no `K₆` is 8-colourable, *provided* the matching theorem (A-020) and the
reference-state argument (A-021 §§2–4) hold for it. -/
theorem k6free_colorable (hM : MatchingTheorem G) (hRef : ReferenceState G)
    (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) : G.Colorable 8 := by
  rw [← colOn_univ_iff]
  by_contra hno
  obtain ⟨U, -, hU⟩ := exists_crit univ hno
  obtain ⟨h, A, R, ho, hmax⟩ := hRef U hU (exists_optimal hU)
  obtain ⟨y, hy, h2⟩ := ho.exists_high_two hM hU hΔ hK
  have := hmax y hy
  omega

end BK9.K6Free

end

/-! ## K6Free.Reference -/

section
/-!
# The reference state (v3 note A-021, §4)

`referenceState`: the hypothesis `ReferenceState G` of `K6Free.Assembly` holds for every graph
with `Δ ≤ 9` and no `K₆`.  Hence `k6free_colorable_of_matching`: the K₆-free theorem needs only
the matching theorem (note A-020).
-/

open Finset Relation

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [Fintype V] {U : Finset V}

/-- In a state with a high, the highs of `Assembly` are exactly the vertices that are `High`. -/
theorem mem_highs_iff_high (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {J R : Finset V} {h v : V} (hh : High G U J R h) : v ∈ highs G J ↔ High G U J R v := by
  have hJ : insert h (J.erase h) = J := insert_erase hh.1
  rw [mem_highs]
  constructor
  · rintro ⟨hvJ, hvc, hv6⟩
    refine ⟨hvJ, ?_⟩
    have := hh.2.of_high hU hΔ hK (v := v) (by rw [hJ]; exact hvJ) (by rw [hJ]; exact hvc)
      (by rw [hJ]; exact hv6)
    rwa [hJ] at this
  · rintro ⟨hvJ, hvo⟩
    refine ⟨hvJ, hvo.1.2.2.2.1, ?_⟩
    rw [← degIn_erase_self]
    exact (hvo.hole_degrees hU hΔ hK).1

/-- States reachable from a state with a high have a high. -/
theorem exists_high_of_reach (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {s s' : Finset V × Finset V} (hs : ∃ y, High G U s.1 s.2 y)
    (hw : ReflTransGen (Step G U) s s') : ∃ y, High G U s'.1 s'.2 y := by
  induction hw with
  | refl => exact hs
  | tail _ hstep _ =>
    obtain ⟨y, p, hy, hp, hJ, hR⟩ := hstep
    exact ⟨p, hJ ▸ hR ▸ Step.high hU hΔ hK hy hp.1⟩

/-- **A-021 §4.**  Let `s₀` be terminal and `s` reachable from it.  For a high `y` of `s` with
mark `Q`, there are a clique `S ⊇ Q` of order at most five and a triangle `D ⊆ S` that is a
component of `G[R₀]`, such that `S = Q` and `D ⊆ Q`, or `S` has order five and `Q` has a unique
common neighbour. -/
theorem support_at_reference (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {s s₀ : Finset V × Finset V}
    (hterm : ∀ c, ReflTransGen (Step G U) s₀ c → ReflTransGen (Step G U) c s₀)
    (hs : ReflTransGen (Step G U) s₀ s) {y : V} (hy : High G U s.1 s.2 y) :
    ∃ S D : Finset V, G.IsClique (S : Set V) ∧ S.card ≤ 5 ∧ markSet G s.2 y ⊆ S ∧ D ⊆ S ∧
      D ⊆ s₀.2 ∧ D.card = 3 ∧ (∀ q ∈ D, ∀ x ∈ s₀.2, G.Adj q x → x ∈ D) ∧
      ((S = markSet G s.2 y ∧ D ⊆ markSet G s.2 y) ∨
        (S.card = 5 ∧ UniqueCommon G U (markSet G s.2 y))) := by
  obtain ⟨p₀, -, hp₀⟩ := hy.2.exists_permitted hU hΔ hK
  have hstep : Step G U s (insert p₀ (s.1.erase y), (insert y s.2).erase p₀) :=
    ⟨y, p₀, hy, hp₀, rfl, rfl⟩
  have h1 := hterm _ (hs.tail hstep)
  obtain ⟨S₀, ht₀, hcase⟩ := tracked_cycle hU hΔ hK hy hp₀ h1 hs
  obtain ⟨M, p, ⟨y', A', R', ho', rfl⟩, hperm, hsub, hclosed, hS, hScard, hQS, hMS, halt⟩ := ht₀
  obtain ⟨hM, -⟩ := ho'.mark_clique hU hΔ hK
  obtain ⟨hQ, -⟩ := hy.2.mark_clique hU hΔ hK
  have hDcard : ((markSet G R' y').erase p).card = 3 := by
    rw [card_erase_of_mem hperm.1, hM.2]
  refine ⟨S₀, (markSet G R' y').erase p, hS, hScard, hQS,
    fun x hx => hMS (mem_erase.mp hx).2, hsub, hDcard, hclosed, ?_⟩
  rcases hcase with hSQ | h5
  · left
    refine ⟨hSQ, ?_⟩
    rcases halt with ⟨-, hMQ⟩ | ⟨h5, -⟩
    · rw [hMQ]
      exact erase_subset _ _
    · rw [hSQ, hQ.2] at h5
      omega
  · exact Or.inr h5

/-- **A-021 §4.**  `ReferenceState` holds: some optimal state has highs inducing a graph of
maximum degree at most one. -/
theorem referenceState (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) : ReferenceState G := by
  classical
  intro U hU ⟨h, A, R, ho⟩
  have hinit : ∃ y, High G U (insert h A, R).1 (insert h A, R).2 y :=
    ⟨h, mem_insert_self h A, by rw [erase_insert ho.1.notMem_left]; exact ho⟩
  obtain ⟨s₀, hreach₀, hterm⟩ := exists_terminal (Step G U) (insert h A, R)
  -- maximise the overlap of `J` with the reference `R₀`
  obtain ⟨s, hs, hmax⟩ := exists_max_image
    (univ.filter fun s : Finset V × Finset V => ReflTransGen (Step G U) s₀ s)
    (fun s => (s.1 ∩ s₀.2).card) ⟨s₀, mem_filter.mpr ⟨mem_univ _, ReflTransGen.refl⟩⟩
  have hs' : ReflTransGen (Step G U) s₀ s := (mem_filter.mp hs).2
  obtain ⟨h', hh'⟩ := exists_high_of_reach hU hΔ hK hinit (hreach₀.trans hs')
  -- every high lies in the reference `R₀`
  have hA : ∀ y, High G U s.1 s.2 y → y ∈ s₀.2 := by
    intro y hy
    by_contra hyR
    obtain ⟨hQ, -⟩ := hy.2.mark_clique hU hΔ hK
    obtain ⟨S, D, hS, hScard, hQS, hDS, hDR, hDcard, -, hcase⟩ :=
      support_at_reference hU hΔ hK hterm hs' hy
    have hex : ∃ p' ∈ markSet G s.2 y, p' ∈ s₀.2 ∧ Permitted G U (markSet G s.2 y) p' := by
      rcases hcase with ⟨-, hDQ⟩ | ⟨h5, huc⟩
      · obtain ⟨p', hp'D, hp'⟩ := hy.2.exists_permitted_three hU hΔ hK hDQ (by rw [hDcard])
        exact ⟨p', hDQ hp'D, hDR hp'D, hp'⟩
      · have hcard : 2 ≤ (markSet G s.2 y ∩ D).card := by
          have h1 := card_union_add_card_inter (markSet G s.2 y) D
          have h2 := card_le_card (union_subset hQS hDS)
          rw [hQ.2, hDcard] at h1
          omega
        obtain ⟨p', hp'X, hp'⟩ :=
          hy.2.exists_permitted_two hU hΔ hK huc inter_subset_left hcard
        exact ⟨p', (mem_inter.mp hp'X).1, hDR (mem_inter.mp hp'X).2, hp'⟩
    obtain ⟨p', hp'Q, hp'R, hp'⟩ := hex
    have hp'y : p' ≠ y := fun h => hyR (h ▸ hp'R)
    have hstep : Step G U s (insert p' (s.1.erase y), (insert y s.2).erase p') :=
      ⟨y, p', hy, hp', rfl, rfl⟩
    have hmem : (insert p' (s.1.erase y), (insert y s.2).erase p') ∈
        univ.filter fun s : Finset V × Finset V => ReflTransGen (Step G U) s₀ s :=
      mem_filter.mpr ⟨mem_univ _, hs'.tail hstep⟩
    have hle := hmax _ hmem
    have hp'J : p' ∉ s.1 := by
      intro hin
      have hp'S : p' ∈ s.2 := (mem_insert.mp (markSet_subset hp'Q)).resolve_left hp'y
      exact disjoint_left.mp hy.2.1.2.2.1 (mem_erase.mpr ⟨hp'y, hin⟩) hp'S
    have hsub : insert p' (s.1 ∩ s₀.2) ⊆ insert p' (s.1.erase y) ∩ s₀.2 := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨mem_insert_self _ _, hp'R⟩
      · obtain ⟨hxJ, hxR⟩ := mem_inter.mp hx
        exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun h => hyR (h ▸ hxR), hxJ⟩), hxR⟩
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem (fun h => hp'J (mem_inter.mp h).1)] at hcard
    simp only at hle
    omega
  -- every high has at most one high neighbour
  refine ⟨h', s.1.erase h', s.2, hh'.2, ?_⟩
  rw [insert_erase hh'.1]
  intro y hyH
  have hy : High G U s.1 s.2 y := (mem_highs_iff_high hU hΔ hK hh').mp hyH
  obtain ⟨hQ, -⟩ := hy.2.mark_clique hU hΔ hK
  obtain ⟨S, D, hS, hScard, hQS, hDS, hDR, hDcard, hclosed, -⟩ :=
    support_at_reference hU hΔ hK hterm hs' hy
  have hyS : y ∈ S := hQS self_mem_markSet
  have hyR₀ : y ∈ s₀.2 := hA y hy
  have hyD : y ∈ D := by
    by_contra hyD
    obtain ⟨q, hq⟩ : D.Nonempty := card_pos.mp (by rw [hDcard]; norm_num)
    exact hyD (hclosed q hq y hyR₀ (hS (hDS hq) hyS (fun h => hyD (h ▸ hq))))
  -- high neighbours of `y` lie in `S`, outside the triangle of `y`, and differ from `y`
  have hPS : (markSet G s.2 y).erase y ⊆ S := fun x hx => hQS (mem_erase.mp hx).2
  have hsub : anchors G (highs G s.1) y ⊆ (S \ (markSet G s.2 y).erase y).erase y := by
    intro y' hy'
    obtain ⟨hy'H, hadj⟩ := mem_anchors.mp hy'
    have hy'h : High G U s.1 s.2 y' := (mem_highs_iff_high hU hΔ hK hh').mp hy'H
    have hy'D : y' ∈ D := hclosed y hyD y' (hA y' hy'h) hadj
    refine mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, mem_sdiff.mpr ⟨hDS hy'D, fun hin => ?_⟩⟩
    obtain ⟨hne, hQin⟩ := mem_erase.mp hin
    have hy'R : y' ∈ s.2 := (mem_insert.mp (markSet_subset hQin)).resolve_left hne
    exact disjoint_left.mp hy.2.1.2.2.1 (mem_erase.mpr ⟨hne, hy'h.1⟩) hy'R
  have h1 := card_le_card hsub
  have h2 : ((S \ (markSet G s.2 y).erase y).erase y).card
      = (S \ (markSet G s.2 y).erase y).card - 1 :=
    card_erase_of_mem (mem_sdiff.mpr ⟨hyS, fun h => (mem_erase.mp h).1 rfl⟩)
  have h3 : (S \ (markSet G s.2 y).erase y).card = S.card - 3 := by
    rw [card_sdiff_of_subset hPS, card_erase_of_mem self_mem_markSet, hQ.2]
  unfold degIn
  omega

/-- **The K₆-free theorem, relative to the matching theorem alone.**  A finite graph with maximum
degree at most nine and no `K₆` is 8-colourable, provided note A-020 holds for it. -/
theorem k6free_colorable_of_matching (hM : MatchingTheorem G) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) : G.Colorable 8 :=
  k6free_colorable hM (referenceState hΔ hK) hΔ hK

end BK9.K6Free

end

/-! ## Hyper.Basic -/

section
/-!
# Hypergraphs for the matching theorem (v3 notes A-019, A-020)

A hypergraph is a finite family `E : Finset (Finset V)` of edges, each of size at least two
(`WF`).  Vertices are the members of edges.  Following the notes:

* a colouring (`HCol`) makes every edge non-monochromatic;
* deleting a vertex deletes every edge through it (`del`);
* the degree (`hdeg`) counts the edges through a vertex;
* a vertex is removable for `k` colours (`Rem`) if deleting it leaves a `k`-colourable family;
* adjacency and cliques (`OAdj`, `OClique`) refer to edges of size two only.

Edges form a set, not a multiset: parallel edges produced by a reduction merge.  That can only
lower degrees, which is the direction every hypothesis of the notes tolerates.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- Every edge has at least two vertices. -/
def WF (E : Finset (Finset V)) : Prop := ∀ e ∈ E, 2 ≤ e.card

/-- `E` has a colouring with `k` colours in which no edge is monochromatic. -/
def HCol (E : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v, c v < k) ∧ ∀ e ∈ E, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b

/-- Delete the vertex `v` together with every edge through it. -/
def del (E : Finset (Finset V)) (v : V) : Finset (Finset V) := E.filter fun e => v ∉ e

/-- The number of edges through `v`. -/
def hdeg (E : Finset (Finset V)) (v : V) : ℕ := (E.filter fun e => v ∈ e).card

/-- `v` is removable for `k` colours. -/
def Rem (E : Finset (Finset V)) (k : ℕ) (v : V) : Prop := HCol (del E v) k

/-- Ordinary adjacency: an edge of size two. -/
def OAdj (E : Finset (Finset V)) (u v : V) : Prop := u ≠ v ∧ ({u, v} : Finset V) ∈ E

/-- An ordinary clique: any two members are joined by an edge of size two. -/
def OClique (E : Finset (Finset V)) (Q : Finset V) : Prop :=
  ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Finset V) ∈ E

/-- The vertices of `E`. -/
def verts (E : Finset (Finset V)) : Finset V := E.biUnion id

theorem mem_verts {E : Finset (Finset V)} {v : V} : v ∈ verts E ↔ ∃ e ∈ E, v ∈ e := by
  simp [verts]

theorem mem_del {E : Finset (Finset V)} {v : V} {e : Finset V} :
    e ∈ del E v ↔ e ∈ E ∧ v ∉ e := by
  simp [del]

omit [DecidableEq V] in
theorem HCol.mono {E F : Finset (Finset V)} {k : ℕ} (h : HCol E k) (hF : F ⊆ E) : HCol F k := by
  obtain ⟨c, hc1, hc2⟩ := h
  exact ⟨c, hc1, fun e he => hc2 e (hF he)⟩

theorem OAdj.symm {E : Finset (Finset V)} {u v : V} (h : OAdj E u v) : OAdj E v u :=
  ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩

/-- **Note A-020 in hypergraph form.**  If `E` is not 5-colourable, some vertex is removable,
every removable vertex has degree at most six, and each removable vertex of degree six has at most
one neighbour (by an edge of size two) among the removable vertices of degree six, then `E`
contains an ordinary six-clique. -/
def HyperMatching (V : Type*) [DecidableEq V] : Prop :=
  ∀ E : Finset (Finset V), WF E → ¬ HCol E 5 → (∃ v, Rem E 5 v) →
    (∀ v, Rem E 5 v → hdeg E v ≤ 6) →
    (∀ v a b, Rem E 5 v → hdeg E v = 6 → Rem E 5 a → hdeg E a = 6 → Rem E 5 b → hdeg E b = 6 →
      OAdj E v a → OAdj E v b → a = b) →
    ∃ Q : Finset V, Q.card = 6 ∧ OClique E Q

end BK9.Hyper

end

/-! ## K6Free.MatchingGraph -/

section
/-!
# From the hypergraph matching theorem to its form for graphs

`Hyper.HyperMatching V` is note A-020 stated for hypergraphs on `V`.  `MatchingTheorem G` is the
same note stated for the induced subgraphs `G[J]` of a simple graph.  This file proves that the
first gives the second (`matchingTheorem_of_hyper`), by reading `G[J]` as the family `edgeFam G J`
of its edges, each a two-element set, and translating every notion:

* `hcol_edgeFam_iff`: colourings (`HCol` against `ColOn`);
* `del_edgeFam`: deleting a vertex (`del` against `Finset.erase`);
* `hdeg_edgeFam`: degrees (`hdeg` against `degIn`);
* `rem_edgeFam_iff`: removable vertices (`Rem` against `removable`);
* `oadj_edgeFam_iff`: adjacency (`OAdj` against `G.Adj` inside `J`);
* `isNClique_of_oclique_edgeFam`: six-cliques (`OClique` against `IsNClique`).

-/

open Finset

namespace BK9.K6Free

open BK9.Hyper

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The edges of `G[J]` as a family of two-element sets. -/
def edgeFam (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) : Finset (Finset V) :=
  ((J ×ˢ J).filter fun p => G.Adj p.1 p.2).image fun p => {p.1, p.2}

omit [DecidableRel G.Adj] in
/-- Two equal pairs agree up to order. -/
theorem pair_eq_pair_cases {u v a b : V} (h : ({u, v} : Finset V) = {a, b}) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have hu : u ∈ ({a, b} : Finset V) := by rw [← h]; simp
  have hv : v ∈ ({a, b} : Finset V) := by rw [← h]; simp
  have ha : a ∈ ({u, v} : Finset V) := by rw [h]; simp
  have hb : b ∈ ({u, v} : Finset V) := by rw [h]; simp
  simp only [mem_insert, mem_singleton] at hu hv ha hb
  rcases hu with h1 | h1 <;> rcases hv with h2 | h2 <;> rcases ha with h3 | h3 <;>
    rcases hb with h4 | h4 <;> grind

theorem mem_edgeFam {J : Finset V} {e : Finset V} :
    e ∈ edgeFam G J ↔ ∃ u ∈ J, ∃ v ∈ J, G.Adj u v ∧ e = {u, v} := by
  simp only [edgeFam, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩
    exact ⟨u, hu, v, hv, huv, rfl⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩

/-- A pair is an edge of the family exactly when it is an edge of `G[J]`. -/
theorem pair_mem_edgeFam {J : Finset V} {u v : V} :
    ({u, v} : Finset V) ∈ edgeFam G J ↔ u ∈ J ∧ v ∈ J ∧ G.Adj u v := by
  rw [mem_edgeFam]
  constructor
  · rintro ⟨a, ha, b, hb, hab, he⟩
    rcases pair_eq_pair_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, hu, v, hv, huv, rfl⟩

/-- Every edge of the family has two vertices. -/
theorem wf_edgeFam (J : Finset V) : WF (edgeFam G J) := by
  intro e he
  obtain ⟨u, -, v, -, huv, rfl⟩ := mem_edgeFam.mp he
  rw [card_pair (G.ne_of_adj huv)]

/-- A colouring of the family is a proper colouring of `G[J]`. -/
theorem colOn_of_hcol_edgeFam {J : Finset V} {k : ℕ} (h : HCol (edgeFam G J) k) :
    ColOn G J k := by
  obtain ⟨c, hc1, hc2⟩ := h
  refine ⟨c, fun v _ => hc1 v, ?_⟩
  intro u hu v hv huv heq
  obtain ⟨a, ha, b, hb, hab⟩ := hc2 {u, v} (pair_mem_edgeFam.mpr ⟨hu, hv, huv⟩)
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hab rfl
  · exact hab heq
  · exact hab heq.symm
  · exact hab rfl

/-- A proper colouring of `G[J]` is a colouring of the family. -/
theorem hcol_edgeFam_of_colOn {J : Finset V} {k : ℕ} (hk : 0 < k) (h : ColOn G J k) :
    HCol (edgeFam G J) k := by
  obtain ⟨c, hc1, hc2⟩ := h
  refine ⟨fun v => if v ∈ J then c v else 0, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ J
    · simp only [hv, ite_true]
      exact hc1 v hv
    · simp only [hv, ite_false]
      exact hk
  · intro e he
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_edgeFam.mp he
    refine ⟨u, by simp, v, by simp, ?_⟩
    simp only [hu, hv, ite_true]
    exact hc2 u hu v hv huv

/-- Colourings of the family are the proper colourings of `G[J]`. -/
theorem hcol_edgeFam_iff {J : Finset V} {k : ℕ} (hk : 0 < k) :
    HCol (edgeFam G J) k ↔ ColOn G J k :=
  ⟨colOn_of_hcol_edgeFam, hcol_edgeFam_of_colOn hk⟩

/-- Deleting a vertex of the family is deleting it from `J`. -/
theorem del_edgeFam (J : Finset V) (v : V) :
    del (edgeFam G J) v = edgeFam G (J.erase v) := by
  ext e
  rw [mem_del, mem_edgeFam, mem_edgeFam]
  constructor
  · rintro ⟨⟨a, ha, b, hb, hab, rfl⟩, hv⟩
    simp only [mem_insert, mem_singleton, not_or] at hv
    exact ⟨a, mem_erase.mpr ⟨fun h => hv.1 h.symm, ha⟩,
      b, mem_erase.mpr ⟨fun h => hv.2 h.symm, hb⟩, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    refine ⟨⟨a, (mem_erase.mp ha).2, b, (mem_erase.mp hb).2, hab, rfl⟩, ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => (mem_erase.mp ha).1 h.symm, fun h => (mem_erase.mp hb).1 h.symm⟩

/-- The edges of the family through a vertex of `J` are its pairs with its neighbours in `J`. -/
theorem filter_mem_edgeFam {J : Finset V} {v : V} (hv : v ∈ J) :
    (edgeFam G J).filter (fun e => v ∈ e) = (anchors G J v).image fun u => {v, u} := by
  ext e
  simp only [mem_filter, mem_image, mem_anchors]
  constructor
  · rintro ⟨he, hve⟩
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_edgeFam.mp he
    simp only [mem_insert, mem_singleton] at hve
    rcases hve with rfl | rfl
    · exact ⟨b, ⟨hb, hab⟩, rfl⟩
    · exact ⟨a, ⟨ha, hab.symm⟩, pair_comm _ _⟩
  · rintro ⟨u, ⟨hu, hvu⟩, rfl⟩
    exact ⟨pair_mem_edgeFam.mpr ⟨hv, hu, hvu⟩, by simp⟩

/-- The degree in the family is the number of neighbours in `J`. -/
theorem hdeg_edgeFam {J : Finset V} {v : V} (hv : v ∈ J) :
    hdeg (edgeFam G J) v = degIn G J v := by
  unfold hdeg degIn
  rw [filter_mem_edgeFam hv]
  apply card_image_of_injOn
  intro a ha b hb hab
  have ha' : G.Adj v a := (mem_anchors.mp (mem_coe.mp ha)).2
  have hb' : G.Adj v b := (mem_anchors.mp (mem_coe.mp hb)).2
  rcases pair_eq_pair_cases hab with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h (G.ne_of_adj hb')

/-- When `G[J]` is not 5-colourable, the removable vertices of the family are those of `G[J]`. -/
theorem rem_edgeFam_iff {J : Finset V} (hJ : ¬ ColOn G J 5) {v : V} :
    Rem (edgeFam G J) 5 v ↔ v ∈ J ∧ ColOn G (J.erase v) 5 := by
  unfold Rem
  rw [del_edgeFam, hcol_edgeFam_iff (by norm_num)]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hv
    rw [erase_eq_of_notMem hv] at h
    exact hJ h
  · exact fun h => h.2

/-- Adjacency in the family is adjacency in `G[J]`. -/
theorem oadj_edgeFam_iff {J : Finset V} {u v : V} :
    OAdj (edgeFam G J) u v ↔ u ∈ J ∧ v ∈ J ∧ G.Adj u v := by
  unfold OAdj
  rw [pair_mem_edgeFam]
  exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h.2.2, h⟩⟩

/-- A six-clique of the family is a `K₆` of `G[J]`. -/
theorem isNClique_of_oclique_edgeFam {J Q : Finset V} (hcard : Q.card = 6)
    (hQ : OClique (edgeFam G J) Q) : Q ⊆ J ∧ G.IsNClique 6 Q := by
  refine ⟨?_, ⟨?_, hcard⟩⟩
  · intro u hu
    obtain ⟨v, hv, hvu⟩ := exists_mem_ne (by omega : 1 < Q.card) u
    exact (pair_mem_edgeFam.mp (hQ u hu v hv hvu.symm)).1
  · intro u hu v hv huv
    exact (pair_mem_edgeFam.mp (hQ u (mem_coe.mp hu) v (mem_coe.mp hv) huv)).2.2

/-- The hypergraph form of note A-020 gives its form for induced subgraphs of a graph. -/
theorem matchingTheorem_of_hyper (h : HyperMatching V) : MatchingTheorem G := by
  intro J hJ hne hdeg6 hmatch
  have hhigh : ∀ v, Rem (edgeFam G J) 5 v → hdeg (edgeFam G J) v = 6 → v ∈ highs G J := by
    intro v hv hv6
    obtain ⟨hvJ, hvc⟩ := (rem_edgeFam_iff hJ).mp hv
    rw [hdeg_edgeFam hvJ] at hv6
    exact mem_highs.mpr ⟨hvJ, hvc, hv6⟩
  have h1 : ∃ v, Rem (edgeFam G J) 5 v := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, (rem_edgeFam_iff hJ).mpr (mem_removable.mp hv)⟩
  have h2 : ∀ v, Rem (edgeFam G J) 5 v → hdeg (edgeFam G J) v ≤ 6 := by
    intro v hv
    obtain ⟨hvJ, hvc⟩ := (rem_edgeFam_iff hJ).mp hv
    rw [hdeg_edgeFam hvJ]
    exact hdeg6 v (mem_removable.mpr ⟨hvJ, hvc⟩)
  have h3 : ∀ v a b, Rem (edgeFam G J) 5 v → hdeg (edgeFam G J) v = 6 →
      Rem (edgeFam G J) 5 a → hdeg (edgeFam G J) a = 6 →
      Rem (edgeFam G J) 5 b → hdeg (edgeFam G J) b = 6 →
      OAdj (edgeFam G J) v a → OAdj (edgeFam G J) v b → a = b := by
    intro v a b hv hv6 ha ha6 hb hb6 hva hvb
    have hvH := hhigh v hv hv6
    have haH : a ∈ anchors G (highs G J) v :=
      mem_anchors.mpr ⟨hhigh a ha ha6, (oadj_edgeFam_iff.mp hva).2.2⟩
    have hbH : b ∈ anchors G (highs G J) v :=
      mem_anchors.mpr ⟨hhigh b hb hb6, (oadj_edgeFam_iff.mp hvb).2.2⟩
    exact card_le_one.mp (hmatch v hvH) a haH b hbH
  obtain ⟨Q, hQ6, hQ⟩ := h (edgeFam G J) (wf_edgeFam J)
    (fun hc => hJ (colOn_of_hcol_edgeFam hc)) h1 h2 h3
  obtain ⟨hQJ, hQc⟩ := isNClique_of_oclique_edgeFam hQ6 hQ
  exact ⟨Q, hQJ, hQc⟩

end BK9.K6Free

end
