import K6Free.Repeats

/-!
# Two witnesses against distinct members of the mark (v3 note A-021, §2, third paragraph)

`u` is a witness against `p`, `v` against `q`, with `p ≠ q`.

* `update_proper`: recolouring one vertex with a colour its neighbours do not use.
* `Optimal.two_witness_four`: `u` has at least four neighbours in `A`.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Recolouring `u` with a colour not used on its neighbours in `A` keeps a proper colouring. -/
theorem update_proper {A : Finset V} {c : V → ℕ} {k : ℕ} {u : V} {a : ℕ}
    (hc1 : ∀ x ∈ A, c x < k) (hc2 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c x ≠ c w) (ha : a < k)
    (hfree : ∀ w ∈ anchors G A u, c w ≠ a) :
    (∀ x ∈ A, Function.update c u a x < k) ∧
      ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → Function.update c u a x ≠ Function.update c u a w := by
  refine ⟨fun x hx => ?_, fun x hx w hw hxw => ?_⟩
  · by_cases h : x = u
    · subst h
      rw [Function.update_self]
      exact ha
    · rw [Function.update_of_ne h]
      exact hc1 x hx
  · by_cases h1 : x = u
    · subst h1
      have h2 : w ≠ x := (G.ne_of_adj hxw).symm
      rw [Function.update_self, Function.update_of_ne h2]
      exact (hfree w (mem_anchors.mpr ⟨hw, hxw⟩)).symm
    · by_cases h2 : w = u
      · subst h2
        rw [Function.update_self, Function.update_of_ne h1]
        exact hfree x (mem_anchors.mpr ⟨hx, hxw.symm⟩)
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hc2 x hx w hw hxw

/-- Extending a colouring to one more vertex with a prescribed free colour, keeping the old
values. -/
theorem extend_colouring {S : Finset V} {e : V → ℕ} {k : ℕ} {x : V} {a : ℕ} (hx : x ∉ S)
    (he1 : ∀ w ∈ S, e w < k) (he2 : ∀ w ∈ S, ∀ w' ∈ S, G.Adj w w' → e w ≠ e w') (ha : a < k)
    (hfree : ∀ w ∈ anchors G S x, e w ≠ a) :
    ∃ e' : V → ℕ, (∀ w ∈ insert x S, e' w < k) ∧
      (∀ w ∈ insert x S, ∀ w' ∈ insert x S, G.Adj w w' → e' w ≠ e' w') ∧ e' x = a ∧
      ∀ w ∈ S, e' w = e w := by
  have hne : ∀ w ∈ S, w ≠ x := fun w hw h => hx (h ▸ hw)
  refine ⟨Function.update e x a, ?_, ?_, Function.update_self .., fun w hw =>
    Function.update_of_ne (hne w hw) ..⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl | h
    · rw [Function.update_self]
      exact ha
    · rw [Function.update_of_ne (hne w h)]
      exact he1 w h
  · intro w hw w' hw' hadj
    rcases mem_insert.mp hw with rfl | h <;> rcases mem_insert.mp hw' with rfl | h'
    · exact absurd hadj G.irrefl
    · rw [Function.update_self, Function.update_of_ne (hne w' h')]
      exact (hfree w' (mem_anchors.mpr ⟨h', hadj⟩)).symm
    · rw [Function.update_self, Function.update_of_ne (hne w h)]
      exact hfree w (mem_anchors.mpr ⟨h, hadj.symm⟩)
    · rw [Function.update_of_ne (hne w h), Function.update_of_ne (hne w' h')]
      exact he2 w h w' h' hadj

variable [Fintype V] {U A R : Finset V} {y : V}

/-- A member of the mark other than two given ones. -/
theorem Optimal.exists_third (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U y A R) (p q : V) :
    ∃ z ∈ markSet G R y, z ≠ p ∧ z ≠ q := by
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  have hcard : (({p, q} : Finset V)).card < (markSet G R y).card := by
    rw [hQ.2]
    exact lt_of_le_of_lt card_le_two (by norm_num)
  obtain ⟨z, hz, hzn⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨z, hz, fun h => hzn (by simp [h]), fun h => hzn (by simp [h])⟩

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
/-- Witnesses against distinct members are distinct. -/
theorem Witness.ne_of_ne {U Q : Finset V} {p q u v : V} (hu : Witness G U Q p u)
    (hv : Witness G U Q q v) (hp : p ∈ Q) (hpq : p ≠ q) : u ≠ v := by
  rintro rfl
  exact hu.2.2.1 (hv.2.2.2 p hp hpq)

/-- **A-021 §2.**  With witnesses against two distinct members, each witness has at least four
neighbours in `A`: otherwise it could change colour alone. -/
theorem Optimal.two_witness_four (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p q u v : V}
    (hp : p ∈ markSet G R y) (hq : q ∈ markSet G R y) (hpq : p ≠ q)
    (hu : Witness G U (markSet G R y) p u) (hv : Witness G U (markSet G R y) q v) :
    4 ≤ degIn G A u := by
  by_contra hlt
  obtain ⟨z, hz, hzp, hzq⟩ := ho.exists_third hU hΔ hK p q
  have huv := hu.ne_of_ne hv hp hpq
  obtain ⟨c, hc1, hc2⟩ := ho.1.2.2.2.1
  obtain ⟨hsame, -, -⟩ := ho.witnesses_same hU hΔ hK hp hq hz hzp hzq hu hv huv hc1 hc2
  have hcard : (insert (c u) ((anchors G A u).image c)).card < (range 5).card := by
    rw [card_range]
    have h1 : ((anchors G A u).image c).card ≤ degIn G A u := card_image_le
    have h2 := card_insert_le (c u) ((anchors G A u).image c)
    omega
  obtain ⟨a, ha, hna⟩ := exists_notMem_of_card hcard
  have hacu : a ≠ c u := fun h => hna (h ▸ mem_insert_self _ _)
  obtain ⟨h1, h2⟩ := update_proper (u := u) hc1 hc2 (mem_range.mp ha) fun w hw h =>
    hna (mem_insert_of_mem (mem_image.mpr ⟨w, hw, h⟩))
  obtain ⟨hsame', -, -⟩ := ho.witnesses_same hU hΔ hK hp hq hz hzp hzq hu hv huv h1 h2
  rw [Function.update_self, Function.update_of_ne huv.symm] at hsame'
  exact hacu (hsame'.trans hsame.symm)

/-- A witness has three neighbours on the mark, so its neighbours in `A` and in `T = R - Q`
number at most six. -/
theorem Optimal.witness_sum (hΔ : ∀ v, G.degree v ≤ 9) (ho : Optimal G U y A R) {p u : V}
    (hp : p ∈ markSet G R y) (hcard : (markSet G R y).card = 4)
    (hu : Witness G U (markSet G R y) p u) :
    degIn G A u + degIn G (R \ markSet G R y) u ≤ 6 := by
  have hf := ho.1
  have hQ3 : 3 ≤ degIn G (markSet G R y) u := by
    have hsub : (markSet G R y).erase p ⊆ anchors G (markSet G R y) u := by
      intro x hx
      obtain ⟨hxp, hxQ⟩ := mem_erase.mp hx
      exact mem_anchors.mpr ⟨hxQ, hu.2.2.2 x hxQ hxp⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hp, hcard] at this
    exact this
  have hd1 : Disjoint A (R \ markSet G R y) :=
    disjoint_left.mpr fun x hxA hxT => disjoint_left.mp hf.2.2.1 hxA (mem_sdiff.mp hxT).1
  have hd2 : Disjoint (A ∪ (R \ markSet G R y)) (markSet G R y) := by
    rw [disjoint_left]
    intro x hx hxQ
    rcases mem_union.mp hx with h | h
    · rcases mem_insert.mp (markSet_subset hxQ) with rfl | h'
      · exact hf.notMem_left h
      · exact disjoint_left.mp hf.2.2.1 h h'
    · exact (mem_sdiff.mp h).2 hxQ
  have hsum := degIn_le_degree (G := G) (A ∪ (R \ markSet G R y) ∪ markSet G R y) u
  rw [degIn_union hd2, degIn_union hd1] at hsum
  have := hΔ u
  omega

/-- **A-021 §2.**  With witnesses `u` against `p` and `v` against `q ≠ p`, the witness `v` has at
least two neighbours in `T = R - Q`.  Otherwise 3-colour `T`, give `u, p` one colour, `v, q`
another and a third member of `Q` the last; the fourth member takes the colour freed in `A`. -/
theorem Optimal.two_witness_T (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p q u v : V}
    (hp : p ∈ markSet G R y) (hq : q ∈ markSet G R y) (hpq : p ≠ q)
    (hu : Witness G U (markSet G R y) p u) (hv : Witness G U (markSet G R y) q v) :
    2 ≤ degIn G (R \ markSet G R y) v := by
  by_contra hlt
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  have hf := ho.1
  have hdis : Disjoint A R := hf.2.2.1
  have huv := hu.ne_of_ne hv hp hpq
  have hu4 := ho.two_witness_four hU hΔ hK hp hq hpq hu hv
  have hus := ho.witness_sum hΔ hp hQ.2 hu
  set Q := markSet G R y with hQdef
  set T := R \ Q with hTdef
  have hTR : T ⊆ R := sdiff_subset
  -- the two remaining members of the mark
  have hqp : q ∈ Q.erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
  have hDcard : ((Q.erase p).erase q).card = 2 := by
    rw [card_erase_of_mem hqp, card_erase_of_mem hp, hQ.2]
  obtain ⟨z₁, z₂, hz12, hD⟩ := card_eq_two.mp hDcard
  have hmemD : ∀ x, x ∈ Q → x ≠ p → x ≠ q → x = z₁ ∨ x = z₂ := by
    intro x hxQ hxp hxq
    have : x ∈ ({z₁, z₂} : Finset V) := hD ▸ mem_erase.mpr ⟨hxq, mem_erase.mpr ⟨hxp, hxQ⟩⟩
    rcases mem_insert.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (mem_singleton.mp h)
  have hz1D : z₁ ∈ (Q.erase p).erase q := hD ▸ mem_insert_self _ _
  have hz2D : z₂ ∈ (Q.erase p).erase q := hD ▸ mem_insert_of_mem (mem_singleton_self _)
  have hz1q := (mem_erase.mp hz1D).1
  have hz1p := (mem_erase.mp (mem_erase.mp hz1D).2).1
  have hz1Q := (mem_erase.mp (mem_erase.mp hz1D).2).2
  have hz2q := (mem_erase.mp hz2D).1
  have hz2p := (mem_erase.mp (mem_erase.mp hz2D).2).1
  have hz2Q := (mem_erase.mp (mem_erase.mp hz2D).2).2
  have huA := ho.witness_mem hU hΔ hK hz1Q hz1p hu
  have hvA := ho.witness_mem hU hΔ hK hz1Q hz1q hv
  -- colourings of the two sides
  obtain ⟨c, hc1, hc2⟩ := hf.2.2.2.1
  obtain ⟨d, hd1, hd2⟩ := hf.2.2.2.2
  obtain ⟨hsame, hnadj, honly⟩ :=
    ho.witnesses_same hU hΔ hK hp hq hz2Q hz2p hz2q hu hv huv hc1 hc2
  -- basic non-memberships
  have hAQ : ∀ x ∈ A, x ∉ Q := by
    intro x hxA hxQ
    rcases mem_insert.mp (markSet_subset hxQ) with rfl | h
    · exact hf.notMem_left hxA
    · exact disjoint_left.mp hdis hxA h
  have hAT : ∀ x ∈ A, x ∉ T := fun x hxA hxT => disjoint_left.mp hdis hxA (hTR hxT)
  have hQT : ∀ x ∈ Q, x ∉ T := fun x hxQ hxT => (mem_sdiff.mp hxT).2 hxQ
  have hnoQT : ∀ x ∈ Q, ∀ w ∈ T, ¬ G.Adj x w := fun x hx w hw hxw =>
    (mem_sdiff.mp hw).2 (ho.mark_closed hU hΔ hK hx (mem_insert_of_mem (hTR hw)) hxw)
  -- three colours for the small side
  have hcu : ((anchors G T u).image d).card < (range 3).card := by
    rw [card_range]
    have h1 : ((anchors G T u).image d).card ≤ degIn G T u := card_image_le
    omega
  obtain ⟨βu, hβu, hβu'⟩ := exists_notMem_of_card hcu
  have hcv : (insert βu ((anchors G T v).image d)).card < (range 3).card := by
    rw [card_range]
    have h1 : ((anchors G T v).image d).card ≤ degIn G T v := card_image_le
    have h2 := card_insert_le βu ((anchors G T v).image d)
    omega
  obtain ⟨βv, hβv, hβv'⟩ := exists_notMem_of_card hcv
  have hβuv : βv ≠ βu := fun h => hβv' (h ▸ mem_insert_self _ _)
  have hcg : (({βu, βv} : Finset ℕ)).card < (range 3).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_le_two (by norm_num)
  obtain ⟨γ, hγ, hγ'⟩ := exists_notMem_of_card hcg
  have hγu : γ ≠ βu := fun h => hγ' (by simp [h])
  have hγv : γ ≠ βv := fun h => hγ' (by simp [h])
  -- build the colouring vertex by vertex
  have hT1 : ∀ w ∈ T, d w < 3 := fun w hw => hd1 w (hTR hw)
  have hT2 : ∀ w ∈ T, ∀ w' ∈ T, G.Adj w w' → d w ≠ d w' := fun w hw w' hw' =>
    hd2 w (hTR hw) w' (hTR hw')
  obtain ⟨e₁, h11, h12, h1u, h1T⟩ := extend_colouring (x := u) (a := βu) (hAT u huA) hT1 hT2
    (mem_range.mp hβu) (fun w hw h => hβu' (mem_image.mpr ⟨w, hw, h⟩))
  have hv1 : v ∉ insert u T := by
    rw [mem_insert]
    rintro (h | h)
    · exact huv h.symm
    · exact hAT v hvA h
  obtain ⟨e₂, h21, h22, h2v, h2S⟩ := extend_colouring (x := v) (a := βv) hv1 h11 h12
    (mem_range.mp hβv) (by
      intro w hw
      obtain ⟨hwS, hvw⟩ := mem_anchors.mp hw
      rcases mem_insert.mp hwS with rfl | h
      · exact absurd hvw.symm hnadj
      · rw [h1T w h]
        exact fun h' => hβv' (mem_insert_of_mem (mem_image.mpr ⟨w, mem_anchors.mpr ⟨h, hvw⟩, h'⟩)))
  have h2u : e₂ u = βu := by rw [h2S u (mem_insert_self _ _), h1u]
  have hp2 : p ∉ insert v (insert u T) := by
    simp only [mem_insert]
    rintro (h | h | h)
    · exact hAQ v hvA (h ▸ hp)
    · exact hAQ u huA (h ▸ hp)
    · exact hQT p hp h
  obtain ⟨e₃, h31, h32, h3p, h3S⟩ := extend_colouring (x := p) (a := βu) hp2 h21 h22
    (mem_range.mp hβu) (by
      intro w hw
      obtain ⟨hwS, hpw⟩ := mem_anchors.mp hw
      rcases mem_insert.mp hwS with rfl | h
      · rw [h2v]
        exact hβuv
      · rcases mem_insert.mp h with rfl | h
        · exact absurd hpw.symm hu.2.2.1
        · exact absurd hpw (hnoQT p hp w h))
  have h3u : e₃ u = βu := by
    rw [h3S u (mem_insert_of_mem (mem_insert_self _ _)), h2u]
  have h3v : e₃ v = βv := by rw [h3S v (mem_insert_self _ _), h2v]
  have hq3 : q ∉ insert p (insert v (insert u T)) := by
    simp only [mem_insert]
    rintro (h | h | h | h)
    · exact hpq h.symm
    · exact hAQ v hvA (h ▸ hq)
    · exact hAQ u huA (h ▸ hq)
    · exact hQT q hq h
  obtain ⟨e₄, h41, h42, h4q, h4S⟩ := extend_colouring (x := q) (a := βv) hq3 h31 h32
    (mem_range.mp hβv) (by
      intro w hw
      obtain ⟨hwS, hqw⟩ := mem_anchors.mp hw
      rcases mem_insert.mp hwS with rfl | h
      · rw [h3p]
        exact hβuv.symm
      · rcases mem_insert.mp h with rfl | h
        · exact absurd hqw.symm hv.2.2.1
        · rcases mem_insert.mp h with rfl | h
          · rw [h3u]
            exact hβuv.symm
          · exact absurd hqw (hnoQT q hq w h))
  have h4u : e₄ u = βu := by
    rw [h4S u (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), h3u]
  have h4v : e₄ v = βv := by rw [h4S v (mem_insert_of_mem (mem_insert_self _ _)), h3v]
  have h4p : e₄ p = βu := by rw [h4S p (mem_insert_self _ _), h3p]
  have hz4 : z₁ ∉ insert q (insert p (insert v (insert u T))) := by
    simp only [mem_insert]
    rintro (h | h | h | h | h)
    · exact hz1q h
    · exact hz1p h
    · exact hAQ v hvA (h ▸ hz1Q)
    · exact hAQ u huA (h ▸ hz1Q)
    · exact hQT z₁ hz1Q h
  obtain ⟨e₅, h51, h52, -, -⟩ := extend_colouring (x := z₁) (a := γ) hz4 h41 h42
    (mem_range.mp hγ) (by
      intro w hw
      obtain ⟨hwS, hzw⟩ := mem_anchors.mp hw
      rcases mem_insert.mp hwS with rfl | h
      · rw [h4q]
        exact hγv.symm
      · rcases mem_insert.mp h with rfl | h
        · rw [h4p]
          exact hγu.symm
        · rcases mem_insert.mp h with rfl | h
          · rw [h4v]
            exact hγv.symm
          · rcases mem_insert.mp h with rfl | h
            · rw [h4u]
              exact hγu.symm
            · exact absurd hzw (hnoQT z₁ hz1Q w h))
  have hR'' : ColOn G (insert z₁ (insert q (insert p (insert v (insert u T))))) 3 :=
    ⟨e₅, h51, h52⟩
  -- the five-colour side
  have hz2A : z₂ ∉ A := fun h => hAQ z₂ h hz2Q
  have hA'' : ColOn G (insert z₂ ((A.erase u).erase v)) 5 := by
    refine colOn_of_free (v := z₂) (c := c) (a := c u) ?_ ?_ (hc1 u huA) ?_
    · intro x hx
      have := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      exact hc1 x (mem_erase.mp (mem_erase.mp this).2).2
    · intro x hx w hw hxw
      have h1 := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      have h2 := (mem_insert.mp (mem_erase.mp hw).2).resolve_left (mem_erase.mp hw).1
      exact hc2 x (mem_erase.mp (mem_erase.mp h1).2).2 w (mem_erase.mp (mem_erase.mp h2).2).2 hxw
    · intro w hw hwc
      obtain ⟨hwJ, hzw⟩ := mem_anchors.mp hw
      have h1 := (mem_insert.mp hwJ).resolve_left (G.ne_of_adj hzw).symm
      have hwv := (mem_erase.mp h1).1
      have hwu := (mem_erase.mp (mem_erase.mp h1).2).1
      have hwA := (mem_erase.mp (mem_erase.mp h1).2).2
      have huN : u ∈ anchors G A z₂ := mem_anchors.mpr ⟨huA, (hu.2.2.2 z₂ hz2Q hz2p).symm⟩
      rcases honly w (mem_anchors.mpr ⟨hwA, hzw⟩) ⟨u, huN, Ne.symm hwu, hwc.symm⟩ with h | h
      · exact hwu h
      · exact hwv h
  -- together they colour `U`
  refine hU.1 ((colOn_union_add hA'' hR'').mono ?_)
  intro x hx
  rw [← hf.union_insert_right] at hx
  rcases mem_union.mp hx with hxA | hxR
  · by_cases h1 : x = u
    · subst h1
      exact mem_union_right _ (by simp)
    · by_cases h2 : x = v
      · subst h2
        exact mem_union_right _ (by simp)
      · exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hxA⟩⟩))
  · by_cases hxQ : x ∈ Q
    · by_cases h1 : x = p
      · subst h1
        exact mem_union_right _ (by simp)
      · by_cases h2 : x = q
        · subst h2
          exact mem_union_right _ (by simp)
        · rcases hmemD x hxQ h1 h2 with rfl | rfl
          · exact mem_union_right _ (by simp)
          · exact mem_union_left _ (mem_insert_self _ _)
    · have hxR' : x ∈ R := by
        rcases mem_insert.mp hxR with rfl | h
        · exact absurd self_mem_markSet hxQ
        · exact h
      have hxT : x ∈ T := mem_sdiff.mpr ⟨hxR', hxQ⟩
      exact mem_union_right _ (by simp [hxT])

/-- **A-021 §2.**  With witnesses against two distinct members, each has exactly two neighbours in
`T` and exactly four in `A`. -/
theorem Optimal.two_witness_exact (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p q u v : V}
    (hp : p ∈ markSet G R y) (hq : q ∈ markSet G R y) (hpq : p ≠ q)
    (hu : Witness G U (markSet G R y) p u) (hv : Witness G U (markSet G R y) q v) :
    degIn G A u = 4 ∧ degIn G A v = 4 := by
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  have h1 := ho.two_witness_four hU hΔ hK hp hq hpq hu hv
  have h2 := ho.two_witness_four hU hΔ hK hq hp hpq.symm hv hu
  have h3 := ho.two_witness_T hU hΔ hK hp hq hpq hu hv
  have h4 := ho.two_witness_T hU hΔ hK hq hp hpq.symm hv hu
  have h5 := ho.witness_sum hΔ hp hQ.2 hu
  have h6 := ho.witness_sum hΔ hq hQ.2 hv
  omega

end BK9.K6Free
