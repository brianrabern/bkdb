import HighSeven.Removability

/-! ## Hyper.Removable -/

section
/-!
# Removable vertices in a hypergraph

* `hcol_of_free`: a colouring of `E - v` and a colour free at `v` colour `E`.
* `le_hdeg_of_rem`: if `E` is not `k`-colourable, a removable vertex lies in at least `k` edges.
* `rem_of_edge`: **trading the hole.**  If a removable `v` lies in at most `k` edges, every other
  vertex of every edge through `v` is removable.
* `inside`, `hcol_add`, `hcol_split`: a family is `(a + b)`-colourable iff its vertices split into
  an `a`-colourable and a `b`-colourable side (edges meeting both sides are free).
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

theorem hcol_of_free {E : Finset (Finset V)} {k : ℕ} {v : V} {c : V → ℕ} (hc1 : ∀ x, c x < k)
    (hc2 : ∀ e ∈ del E v, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) {a : ℕ} (ha : a < k)
    (hfree : ∀ e ∈ E, v ∈ e → ∃ w ∈ e, w ≠ v ∧ c w ≠ a) : HCol E k := by
  refine ⟨Function.update c v a, ?_, ?_⟩
  · intro x
    by_cases h : x = v
    · subst h
      rw [Function.update_self]
      exact ha
    · rw [Function.update_of_ne h]
      exact hc1 x
  · intro e he
    by_cases hv : v ∈ e
    · obtain ⟨w, hw, hwv, hwa⟩ := hfree e he hv
      refine ⟨w, hw, v, hv, ?_⟩
      rw [Function.update_of_ne hwv, Function.update_self]
      exact hwa
    · obtain ⟨x, hx, y, hy, hxy⟩ := hc2 e (mem_del.mpr ⟨he, hv⟩)
      refine ⟨x, hx, y, hy, ?_⟩
      rw [Function.update_of_ne (fun h : x = v => hv (h ▸ hx)),
        Function.update_of_ne (fun h : y = v => hv (h ▸ hy))]
      exact hxy

/-- Some member of `e` other than `v` (junk value `v` if there is none). -/
noncomputable def pick (v : V) (e : Finset V) : V :=
  if h : (e.erase v).Nonempty then h.choose else v

theorem pick_spec {v : V} {e : Finset V} (he : 2 ≤ e.card) (hv : v ∈ e) :
    pick v e ∈ e ∧ pick v e ≠ v := by
  have hne : (e.erase v).Nonempty := by
    rw [← card_pos, card_erase_of_mem hv]
    omega
  unfold pick
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact ⟨(mem_erase.mp hne.choose_spec).2, (mem_erase.mp hne.choose_spec).1⟩

/-- If `E` is not `k`-colourable, a removable vertex lies in at least `k` edges. -/
theorem le_hdeg_of_rem {E : Finset (Finset V)} {k : ℕ} {v : V} (hwf : WF E)
    (hE : ¬ HCol E k) (hr : Rem E k v) : k ≤ hdeg E v := by
  by_contra hlt
  obtain ⟨c, hc1, hc2⟩ := hr
  have hcard : (((E.filter fun e => v ∈ e).image fun e => c (pick v e))).card
      < (range k).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le (not_le.mp hlt)
  obtain ⟨a, ha, hna⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine hE (hcol_of_free hc1 hc2 (mem_range.mp ha) fun e he hv => ?_)
  obtain ⟨h1, h2⟩ := pick_spec (hwf e he) hv
  exact ⟨pick v e, h1, h2, fun h => hna (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hv⟩, h⟩)⟩

/-- **Trading the hole.**  If `E` is not `k`-colourable, `v` is removable and lies in at most `k`
edges, then every other vertex of an edge through `v` is removable. -/
theorem rem_of_edge {E : Finset (Finset V)} {k : ℕ} {v u : V} {e₀ : Finset V} (hwf : WF E)
    (hE : ¬ HCol E k) (hr : Rem E k v) (hd : hdeg E v ≤ k) (he₀ : e₀ ∈ E) (hv : v ∈ e₀)
    (hu : u ∈ e₀) (huv : u ≠ v) : Rem E k u := by
  obtain ⟨c, hc1, hc2⟩ := hr
  refine ⟨Function.update c v (c u), ?_, ?_⟩
  · intro x
    by_cases h : x = v
    · subst h
      rw [Function.update_self]
      exact hc1 u
    · rw [Function.update_of_ne h]
      exact hc1 x
  · intro g hg
    obtain ⟨hgE, hug⟩ := mem_del.mp hg
    by_cases hvg : v ∈ g
    · -- some member of `g - v` has a colour other than that of `u`
      by_contra hno
      have hall : ∀ w ∈ g, w ≠ v → c w = c u := by
        intro w hw hwv
        by_contra hne
        refine hno ⟨w, hw, v, hvg, ?_⟩
        rw [Function.update_of_ne hwv, Function.update_self]
        exact hne
      have hne : e₀ ≠ g := fun h => hug (h ▸ hu)
      have hge : g ∈ (E.filter fun e => v ∈ e).erase e₀ :=
        mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨hgE, hvg⟩⟩
      have hcard : (insert (c u) (((((E.filter fun e => v ∈ e).erase e₀).erase g).image
          fun e => c (pick v e)))).card < (range k).card := by
        rw [card_range]
        have h1 := card_insert_le (c u) (((((E.filter fun e => v ∈ e).erase e₀).erase g).image
          fun e => c (pick v e)))
        have h2 : (((((E.filter fun e => v ∈ e).erase e₀).erase g).image
            fun e => c (pick v e))).card ≤ (((E.filter fun e => v ∈ e).erase e₀).erase g).card :=
          card_image_le
        have h3 : (((E.filter fun e => v ∈ e).erase e₀).erase g).card + 2 = hdeg E v := by
          rw [card_erase_of_mem hge, card_erase_of_mem (mem_filter.mpr ⟨he₀, hv⟩)]
          have : 2 ≤ (E.filter fun e => v ∈ e).card := by
            have := card_pos.mpr ⟨g, hge⟩
            rw [card_erase_of_mem (mem_filter.mpr ⟨he₀, hv⟩)] at this
            omega
          unfold hdeg
          omega
        omega
      obtain ⟨a, ha, hna⟩ := exists_mem_notMem_of_card_lt_card hcard
      have hacu : c u ≠ a := fun h => hna (h ▸ mem_insert_self _ _)
      refine hE (hcol_of_free hc1 hc2 (mem_range.mp ha) fun e he hve => ?_)
      by_cases h1 : e = e₀
      · exact ⟨u, h1 ▸ hu, huv, hacu⟩
      · by_cases h2 : e = g
        · obtain ⟨hp1, hp2⟩ := pick_spec (hwf g hgE) hvg
          exact ⟨pick v g, h2 ▸ hp1, hp2, (hall _ hp1 hp2) ▸ hacu⟩
        · obtain ⟨hp1, hp2⟩ := pick_spec (hwf e he) hve
          refine ⟨pick v e, hp1, hp2, fun h => hna (mem_insert_of_mem (mem_image.mpr
            ⟨e, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_filter.mpr ⟨he, hve⟩⟩⟩, h⟩))⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hc2 g (mem_del.mpr ⟨hgE, hvg⟩)
      refine ⟨x, hx, y, hy, ?_⟩
      rw [Function.update_of_ne (fun h : x = v => hvg (h ▸ hx)),
        Function.update_of_ne (fun h : y = v => hvg (h ▸ hy))]
      exact hxy

/-! ### Sides -/

/-- The edges contained in `X`. -/
def inside (E : Finset (Finset V)) (X : Finset V) : Finset (Finset V) := E.filter fun e => e ⊆ X

theorem mem_inside {E : Finset (Finset V)} {X e : Finset V} :
    e ∈ inside E X ↔ e ∈ E ∧ e ⊆ X := by
  simp [inside]

theorem inside_subset (E : Finset (Finset V)) (X : Finset V) : inside E X ⊆ E :=
  filter_subset _ _

theorem del_inside {E : Finset (Finset V)} {X : Finset V} {v : V} :
    del (inside E X) v = inside E (X.erase v) := by
  ext e
  simp only [mem_del, mem_inside, subset_erase]
  tauto

/-- Two sides coloured from disjoint palettes colour the whole family. -/
theorem hcol_add {E : Finset (Finset V)} {X Y : Finset V} {a b : ℕ}
    (hX : HCol (inside E X) a) (hY : HCol (inside E Y) b) (hcov : ∀ e ∈ E, e ⊆ X ∪ Y)
    (hdis : Disjoint X Y) (hb : 0 < b) : HCol E (a + b) := by
  obtain ⟨cX, hX1, hX2⟩ := hX
  obtain ⟨cY, hY1, hY2⟩ := hY
  refine ⟨fun v => if v ∈ X then cX v else a + cY v, ?_, ?_⟩
  · intro v
    by_cases h : v ∈ X
    · simp only [h, ite_true]
      have := hX1 v
      omega
    · simp only [h, ite_false]
      have := hY1 v
      omega
  · intro e he
    by_cases h1 : e ⊆ X
    · obtain ⟨x, hx, y, hy, hxy⟩ := hX2 e (mem_inside.mpr ⟨he, h1⟩)
      refine ⟨x, hx, y, hy, ?_⟩
      simp only [h1 hx, h1 hy, ite_true]
      exact hxy
    · by_cases h2 : e ⊆ Y
      · obtain ⟨x, hx, y, hy, hxy⟩ := hY2 e (mem_inside.mpr ⟨he, h2⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        have hxX : x ∉ X := fun h => disjoint_left.mp hdis h (h2 hx)
        have hyX : y ∉ X := fun h => disjoint_left.mp hdis h (h2 hy)
        simp only [hxX, hyX, ite_false]
        omega
      · obtain ⟨x, hx, hxX⟩ := not_subset.mp h1
        obtain ⟨y, hy, hyY⟩ := not_subset.mp h2
        have hyX : y ∈ X := (mem_union.mp (hcov e he hy)).resolve_right hyY
        refine ⟨x, hx, y, hy, ?_⟩
        simp only [hxX, hyX, ite_false, ite_true]
        have := hX1 y
        omega

/-- A colouring with `a + b` colours splits any vertex set into an `a`-colourable and a
`b`-colourable side. -/
theorem hcol_split {E : Finset (Finset V)} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : HCol E (a + b)) (W : Finset V) :
    ∃ X Y, X ∪ Y = W ∧ Disjoint X Y ∧ HCol (inside E X) a ∧ HCol (inside E Y) b := by
  obtain ⟨c, hc1, hc2⟩ := h
  refine ⟨W.filter (fun v => c v < a), W.filter (fun v => ¬ c v < a), ?_, ?_, ?_, ?_⟩
  · ext v
    simp only [mem_union, mem_filter]
    tauto
  · rw [disjoint_left]
    intro v hv hv'
    exact (mem_filter.mp hv').2 (mem_filter.mp hv).2
  · refine ⟨fun v => if c v < a then c v else 0, fun v => ?_, fun e he => ?_⟩
    · by_cases h : c v < a
      · simp only [h, ite_true]
      · simp only [h, ite_false]
        exact ha
    · obtain ⟨heE, hsub⟩ := mem_inside.mp he
      obtain ⟨x, hx, y, hy, hxy⟩ := hc2 e heE
      refine ⟨x, hx, y, hy, ?_⟩
      simp only [(mem_filter.mp (hsub hx)).2, (mem_filter.mp (hsub hy)).2, ite_true]
      exact hxy
  · refine ⟨fun v => c v - a, fun v => ?_, fun e he => ?_⟩
    · have := hc1 v
      show c v - a < b
      omega
    · obtain ⟨heE, hsub⟩ := mem_inside.mp he
      obtain ⟨x, hx, y, hy, hxy⟩ := hc2 e heE
      refine ⟨x, hx, y, hy, ?_⟩
      have h1 := (mem_filter.mp (hsub hx)).2
      have h2 := (mem_filter.mp (hsub hy)).2
      show c x - a ≠ c y - a
      omega

end BK9.Hyper

end

/-! ## Hyper.TwoCol -/

section
/-!
# Two-colourability of families with every vertex in at most two members

`exists_odd_core`: a family of sets of size at least two, in which every vertex lies in at most two
members and which is not 2-colourable, contains a nonempty closed edge-critical subfamily of
2-element sets that is not 2-colourable.

`ordinary_of_critical`: if moreover every vertex deletion leaves a 2-colourable family, then every
member has exactly two elements.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- Degrees are monotone in the family. -/
theorem hdeg_mono {E F : Finset (Finset V)} (h : E ⊆ F) (v : V) : hdeg E v ≤ hdeg F v :=
  card_le_card (filter_subset_filter _ h)

/-- A member of `F` through `v` that is not in the subfamily `C` adds one to the degree. -/
theorem hdeg_succ_le {C F : Finset (Finset V)} {g : Finset V} {v : V} (hCF : C ⊆ F)
    (hg : g ∈ F) (hgC : g ∉ C) (hv : v ∈ g) : hdeg C v + 1 ≤ hdeg F v := by
  unfold hdeg
  have h1 : g ∉ C.filter (fun e => v ∈ e) := fun h => hgC (mem_filter.1 h).1
  rw [← card_insert_of_notMem h1]
  apply card_le_card
  intro x hx
  rw [mem_insert] at hx
  rcases hx with rfl | hx
  · exact mem_filter.2 ⟨hg, hv⟩
  · exact mem_filter.2 ⟨hCF (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩

omit [DecidableEq V] in
/-- A family that is not 2-colourable is nonempty. -/
theorem nonempty_of_not_hcol {C : Finset (Finset V)} (h : ¬ HCol C 2) : C.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  subst hne
  exact h ⟨fun _ => 0, fun _ => by norm_num, fun e he => absurd he (notMem_empty e)⟩

/-- Every family that is not 2-colourable has an edge-critical subfamily that is not
2-colourable. -/
theorem exists_edge_critical (F : Finset (Finset V)) (hF : ¬ HCol F 2) :
    ∃ C ⊆ F, ¬ HCol C 2 ∧ ∀ g ∈ C, HCol (C.erase g) 2 := by
  revert hF
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hF
    by_cases h : ∀ g ∈ F, HCol (F.erase g) 2
    · exact ⟨F, Subset.refl _, hF, h⟩
    · push Not at h
      obtain ⟨g, hg, hng⟩ := h
      obtain ⟨C, hC, h1, h2⟩ := ih (F.erase g) (erase_ssubset hg) hng
      exact ⟨C, hC.trans (erase_subset _ _), h1, h2⟩

/-- In an edge-critical family that is not 2-colourable, every vertex of a member lies in at
least two members. -/
theorem two_le_hdeg_of_critical {C : Finset (Finset V)} (hwf : WF C) (hC : ¬ HCol C 2)
    (hcrit : ∀ g ∈ C, HCol (C.erase g) 2) {g : Finset V} (hg : g ∈ C) {v : V} (hv : v ∈ g) :
    2 ≤ hdeg C v := by
  by_contra hlt
  have hle : (C.filter fun e => v ∈ e).card ≤ 1 := by unfold hdeg at hlt; omega
  have huniq : ∀ h ∈ C, v ∈ h → h = g := fun h hh hvh =>
    card_le_one.1 hle h (mem_filter.2 ⟨hh, hvh⟩) g (mem_filter.2 ⟨hg, hv⟩)
  obtain ⟨c, hc2, hc⟩ := hcrit g hg
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ g, w ≠ v := by
    have := hwf g hg
    exact exists_mem_ne (by omega) v
  apply hC
  refine ⟨Function.update c v (1 - c w), ?_, ?_⟩
  · intro x
    by_cases hx : x = v
    · subst hx
      rw [Function.update_self]
      have := hc2 w
      omega
    · rw [Function.update_of_ne hx]
      exact hc2 x
  · intro h hh
    by_cases hhg : h = g
    · subst hhg
      refine ⟨v, hv, w, hw, ?_⟩
      rw [Function.update_self, Function.update_of_ne hwv]
      have := hc2 w
      omega
    · have hvh : v ∉ h := fun hvh => hhg (huniq h hh hvh)
      obtain ⟨a, ha, b, hb, hab⟩ := hc h (mem_erase.2 ⟨hhg, hh⟩)
      have hav : a ≠ v := fun h' => hvh (h' ▸ ha)
      have hbv : b ≠ v := fun h' => hvh (h' ▸ hb)
      refine ⟨a, ha, b, hb, ?_⟩
      rw [Function.update_of_ne hav, Function.update_of_ne hbv]
      exact hab

/-- If `F` has all degrees at most two and contains a subfamily of 2-element sets that is not
2-colourable, then it contains a closed edge-critical one. -/
theorem core_of_ordinary_sub {F C : Finset (Finset V)} (hwf : WF F) (hdg : ∀ v, hdeg F v ≤ 2)
    (hCF : C ⊆ F) (hcard : ∀ e ∈ C, e.card = 2) (hC : ¬ HCol C 2) :
    ∃ C ⊆ F, C.Nonempty ∧ (∀ e ∈ C, e.card = 2) ∧
      (∀ g ∈ F, (∃ e ∈ C, ¬ Disjoint g e) → g ∈ C) ∧ ¬ HCol C 2 ∧
        ∀ g ∈ C, HCol (C.erase g) 2 := by
  obtain ⟨D, hDC, hD, hcrit⟩ := exists_edge_critical C hC
  refine ⟨D, hDC.trans hCF, nonempty_of_not_hcol hD, fun e he => hcard e (hDC he), ?_, hD, hcrit⟩
  rintro g hg ⟨e, he, hge⟩
  by_contra hgD
  obtain ⟨v, hvg, hve⟩ := not_disjoint_iff.1 hge
  have h1 := two_le_hdeg_of_critical (fun e he => hwf e (hDC.trans hCF he)) hD hcrit he hve
  have h2 := hdeg_succ_le (hDC.trans hCF) hg hgD hvg
  have h3 := hdg v
  omega

/-- `exists_odd_core`, by strong induction on the total size of the members. -/
theorem exists_odd_core_aux (n : ℕ) : ∀ F : Finset (Finset V), ∑ e ∈ F, e.card = n → WF F →
    (∀ v, hdeg F v ≤ 2) → ¬ HCol F 2 →
    ∃ C ⊆ F, C.Nonempty ∧ (∀ e ∈ C, e.card = 2) ∧
      (∀ g ∈ F, (∃ e ∈ C, ¬ Disjoint g e) → g ∈ C) ∧ ¬ HCol C 2 ∧
        ∀ g ∈ C, HCol (C.erase g) 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hn hwf hdg hF
  by_cases hall : ∀ e ∈ F, e.card = 2
  · exact core_of_ordinary_sub hwf hdg (Subset.refl _) hall hF
  push Not at hall
  obtain ⟨e, heF, he2⟩ := hall
  have he3 : 3 ≤ e.card := by have := hwf e heF; omega
  obtain ⟨u, hu⟩ : e.Nonempty := card_pos.1 (by omega)
  -- shrink `e` to `p = e.erase u`
  obtain ⟨p, hp⟩ : ∃ p, p = e.erase u := ⟨_, rfl⟩
  have hpcard : p.card = e.card - 1 := by rw [hp]; exact card_erase_of_mem hu
  have hpe : p ⊆ e := by rw [hp]; exact erase_subset _ _
  have hup : u ∉ p := by rw [hp]; exact notMem_erase u e
  have hpne : p ≠ e := fun h => hup (h ▸ hu)
  obtain ⟨F', hF'⟩ : ∃ F', F' = insert p (F.erase e) := ⟨_, rfl⟩
  have hwf' : WF F' := by
    intro h hh
    rw [hF'] at hh
    rcases mem_insert.1 hh with rfl | hh
    · omega
    · exact hwf h (mem_of_mem_erase hh)
  have hdg' : ∀ v, hdeg F' v ≤ 2 := by
    intro v
    refine le_trans ?_ (hdg v)
    by_cases hvp : v ∈ p
    · have h1 : hdeg F' v ≤ hdeg (F.erase e) v + 1 := by
        unfold hdeg
        rw [hF', filter_insert]
        simp only [hvp, ↓reduceIte]
        exact card_insert_le _ _
      have h2 := hdeg_succ_le (erase_subset e F) heF (notMem_erase e F) (hpe hvp)
      omega
    · have h1 : hdeg F' v ≤ hdeg (F.erase e) v := by
        unfold hdeg
        rw [hF', filter_insert]
        simp only [hvp, ↓reduceIte, le_refl]
      exact h1.trans (hdeg_mono (erase_subset _ _) v)
  have hsum' : ∑ h ∈ F', h.card < n := by
    have h1 : ∑ h ∈ F', h.card ≤ p.card + ∑ h ∈ F.erase e, h.card := by
      by_cases hpm : p ∈ F.erase e
      · rw [hF', insert_eq_of_mem hpm]
        omega
      · rw [hF', sum_insert hpm]
    have h2 : e.card + ∑ h ∈ F.erase e, h.card = ∑ h ∈ F, h.card :=
      add_sum_erase F (fun h => h.card) heF
    omega
  have hF'n : ¬ HCol F' 2 := by
    rintro ⟨c, hc2, hc⟩
    refine hF ⟨c, hc2, fun g hg => ?_⟩
    by_cases hge : g = e
    · obtain ⟨a, ha, b, hb, hab⟩ := hc p (by rw [hF']; exact mem_insert_self _ _)
      exact ⟨a, hge ▸ hpe ha, b, hge ▸ hpe hb, hab⟩
    · exact hc g (by rw [hF']; exact mem_insert_of_mem (mem_erase.2 ⟨hge, hg⟩))
  obtain ⟨C', hC'F', -, hC'card, hC'closed, hC'n, hC'crit⟩ :=
    ih _ hsum' F' rfl hwf' hdg' hF'n
  have hwfC' : WF C' := fun h hh => hwf' h (hC'F' hh)
  -- a subfamily of `F'` avoiding `p` is a subfamily of `F`
  have hDF : ∀ D : Finset (Finset V), D ⊆ F' → p ∉ D → D ⊆ F := by
    intro D hD hpD h hh
    have := hD hh
    rw [hF'] at this
    rcases mem_insert.1 this with rfl | h'
    · exact absurd hh hpD
    · exact mem_of_mem_erase h'
  by_cases hpC : p ∈ C'
  swap
  · exact core_of_ordinary_sub hwf hdg (hDF C' hC'F' hpC) hC'card hC'n
  by_cases hF'' : HCol (F' \ C') 2
  swap
  · have hsub : F' \ C' ⊆ F' := sdiff_subset
    have hsum'' : ∑ h ∈ F' \ C', h.card < n :=
      lt_of_le_of_lt (sum_le_sum_of_subset hsub) hsum'
    obtain ⟨C'', hC''sub, -, hC''card, -, hC''n, -⟩ :=
      ih _ hsum'' (F' \ C') rfl (fun h hh => hwf' h (hsub hh))
        (fun v => (hdeg_mono hsub v).trans (hdg' v)) hF''
    exact core_of_ordinary_sub hwf hdg
      (hDF C'' (hC''sub.trans hsub) (fun h => (mem_sdiff.1 (hC''sub h)).2 hpC)) hC''card hC''n
  -- remaining case: `p ∈ C'` and `F' \ C'` is 2-colourable; build a 2-colouring of `F`
  exfalso
  obtain ⟨c'', hc''2, hc''⟩ := hF''
  have hpF : p ∉ F := by
    intro hpF
    have hpFe : p ∈ F.erase e := mem_erase.2 ⟨hpne, hpF⟩
    have hF'eq : F' = F.erase e := by rw [hF']; exact insert_eq_of_mem hpFe
    obtain ⟨a, ha⟩ : p.Nonempty := card_pos.1 (by omega)
    have h1 := two_le_hdeg_of_critical hwfC' hC'n hC'crit hpC ha
    have h2 : hdeg C' a ≤ hdeg (F.erase e) a := hdeg_mono (hF'eq ▸ hC'F') a
    have h3 := hdeg_succ_le (erase_subset e F) heF (notMem_erase e F) (hpe ha)
    have h4 := hdg a
    omega
  have huC : ∀ h ∈ C', u ∉ h := by
    intro h hh huh
    have h1 := two_le_hdeg_of_critical hwfC' hC'n hC'crit hh huh
    have h2 : hdeg C' u ≤ hdeg (F.erase e) u := by
      apply card_le_card
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      have := hC'F' hx1
      rw [hF'] at this
      rcases mem_insert.1 this with rfl | hx3
      · exact absurd hx2 hup
      · exact mem_filter.2 ⟨hx3, hx2⟩
    have h3 := hdeg_succ_le (erase_subset e F) heF (notMem_erase e F) hu
    have h4 := hdg u
    omega
  obtain ⟨a, ha⟩ : p.Nonempty := card_pos.1 (by omega)
  obtain ⟨d, hd2, hdcol, hda⟩ : ∃ d : V → ℕ, (∀ v, d v < 2) ∧
      (∀ h ∈ C'.erase p, ∃ x ∈ h, ∃ y ∈ h, d x ≠ d y) ∧ d a ≠ c'' u := by
    obtain ⟨d', hd'2, hd'col⟩ := hC'crit p hpC
    by_cases hda : d' a = c'' u
    · refine ⟨fun v => 1 - d' v, fun v => by show 1 - d' v < 2; omega, ?_, ?_⟩
      · intro h hh
        obtain ⟨x, hx, y, hy, hxy⟩ := hd'col h hh
        refine ⟨x, hx, y, hy, ?_⟩
        have := hd'2 x
        have := hd'2 y
        show 1 - d' x ≠ 1 - d' y
        omega
      · have := hc''2 u
        show 1 - d' a ≠ c'' u
        omega
    · exact ⟨d', hd'2, hd'col, hda⟩
  apply hF
  refine ⟨fun v => if v ∈ verts C' then d v else c'' v, fun v => ?_, fun g hg => ?_⟩
  · show (if v ∈ verts C' then d v else c'' v) < 2
    split_ifs
    · exact hd2 v
    · exact hc''2 v
  · by_cases hge : g = e
    · have hav : a ∈ verts C' := mem_verts.2 ⟨p, hpC, ha⟩
      have huv : u ∉ verts C' := fun h => by
        obtain ⟨h', hh', hu'⟩ := mem_verts.1 h
        exact huC h' hh' hu'
      refine ⟨a, hge ▸ hpe ha, u, hge ▸ hu, ?_⟩
      simp only [hav, huv, ↓reduceIte]
      exact hda
    · have hgF' : g ∈ F' := by rw [hF']; exact mem_insert_of_mem (mem_erase.2 ⟨hge, hg⟩)
      have hgp : g ≠ p := fun h => hpF (h ▸ hg)
      by_cases hgC : g ∈ C'
      · obtain ⟨x, hx, y, hy, hxy⟩ := hdcol g (mem_erase.2 ⟨hgp, hgC⟩)
        have hxv : x ∈ verts C' := mem_verts.2 ⟨g, hgC, hx⟩
        have hyv : y ∈ verts C' := mem_verts.2 ⟨g, hgC, hy⟩
        refine ⟨x, hx, y, hy, ?_⟩
        simp only [hxv, hyv, ↓reduceIte]
        exact hxy
      · obtain ⟨x, hx, y, hy, hxy⟩ := hc'' g (mem_sdiff.2 ⟨hgF', hgC⟩)
        have hnv : ∀ z ∈ g, z ∉ verts C' := by
          intro z hz hzv
          obtain ⟨h', hh', hz'⟩ := mem_verts.1 hzv
          exact hgC (hC'closed g hgF' ⟨h', hh', not_disjoint_iff.2 ⟨z, hz, hz'⟩⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        simp only [hnv x hx, hnv y hy, ↓reduceIte]
        exact hxy

/-- A family of sets of size ≥ 2 in which every vertex lies in at most two members, and which is
not 2-colourable, contains a nonempty subfamily `C` of 2-element sets that is closed (every member
of `F` meeting a member of `C` is in `C`), not 2-colourable, and edge-critical. -/
theorem exists_odd_core {F : Finset (Finset V)} (hwf : WF F)
    (hdeg : ∀ v, hdeg F v ≤ 2) (hF : ¬ HCol F 2) :
    ∃ C ⊆ F, C.Nonempty ∧ (∀ e ∈ C, e.card = 2) ∧
      (∀ g ∈ F, (∃ e ∈ C, ¬ Disjoint g e) → g ∈ C) ∧ ¬ HCol C 2 ∧ ∀ g ∈ C, HCol (C.erase g) 2 :=
  exists_odd_core_aux _ F rfl hwf hdeg hF

/-- If moreover deleting any vertex of `F` leaves a 2-colourable family, every member of `F` has
exactly two elements. -/
theorem ordinary_of_critical {F : Finset (Finset V)} (hwf : WF F)
    (hdeg : ∀ v, hdeg F v ≤ 2) (hF : ¬ HCol F 2) (hcrit : ∀ v ∈ verts F, HCol (del F v) 2) :
    ∀ e ∈ F, e.card = 2 := by
  obtain ⟨C, hCF, -, hcard, hclosed, hCn, -⟩ := exists_odd_core hwf hdeg hF
  intro g hg
  by_cases hgC : g ∈ C
  · exact hcard g hgC
  exfalso
  obtain ⟨v, hv⟩ : g.Nonempty := card_pos.1 (by have := hwf g hg; omega)
  apply hCn
  refine (hcrit v (mem_verts.2 ⟨g, hg, hv⟩)).mono ?_
  intro h hh
  refine mem_del.2 ⟨hCF hh, fun hvh => ?_⟩
  exact hgC (hclosed g hg ⟨h, hh, not_disjoint_iff.2 ⟨v, hv, hvh⟩⟩)

end BK9.Hyper

end

/-! ## Hyper.Split -/

section
/-!
# Splits into two 2-colourable sides (v3 note A-019 §1, first half)

A *split* of `E` is a hole `h` and a partition of the other vertices into two sides `A`, `B` whose
inside edges are 2-colourable.  Its cost is the number of edges inside the sides.  An optimal split
minimises the cost over all holes.

For an optimal split of a family that is not 4-colourable, with `F = inside E (A + h)`:

* `OptSplit.not_hcol_side`: `F` is not 2-colourable;
* `OptSplit.two_le_side`: the hole lies in at least two edges of `F`;
* `OptSplit.side_le`: a vertex removable in `F` lies in no more edges of `F` than the hole;
* `OptSplit.move`: such a vertex with equally many edges is the hole of another optimal split;
* `OptSplit.side_add_le`: the two sides use disjoint sets of edges at the hole.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- A hole and two 2-colourable sides. -/
def Split (E : Finset (Finset V)) (h : V) (A B : Finset V) : Prop :=
  h ∈ verts E ∧ A ∪ B = (verts E).erase h ∧ Disjoint A B ∧
    HCol (inside E A) 2 ∧ HCol (inside E B) 2

/-- The number of edges inside the two sides. -/
def scost (E : Finset (Finset V)) (A B : Finset V) : ℕ := (inside E A).card + (inside E B).card

/-- A split of minimum cost over all holes. -/
def OptSplit (E : Finset (Finset V)) (h : V) (A B : Finset V) : Prop :=
  Split E h A B ∧ ∀ h' A' B', Split E h' A' B' → scost E A B ≤ scost E A' B'

theorem subset_verts {E : Finset (Finset V)} {e : Finset V} (he : e ∈ E) : e ⊆ verts E :=
  fun _ hv => mem_verts.mpr ⟨e, he, hv⟩

theorem hdeg_pos_iff {E : Finset (Finset V)} {v : V} : 0 < hdeg E v ↔ v ∈ verts E := by
  unfold hdeg
  rw [card_pos, mem_verts]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e, mem_filter.mpr ⟨he, hv⟩⟩

theorem card_del_add_hdeg (E : Finset (Finset V)) (v : V) :
    (del E v).card + hdeg E v = E.card := by
  unfold del hdeg
  rw [add_comm]
  exact card_filter_add_card_filter_not (s := E) (p := fun e => v ∈ e)

omit [DecidableEq V] in
theorem WF.mono {E F : Finset (Finset V)} (h : WF E) (hF : F ⊆ E) : WF F := fun e he => h e (hF he)

section Split

variable {E : Finset (Finset V)} {h : V} {A B : Finset V}

theorem Split.symm (hs : Split E h A B) : Split E h B A :=
  ⟨hs.1, by rw [union_comm]; exact hs.2.1, hs.2.2.1.symm, hs.2.2.2.2, hs.2.2.2.1⟩

theorem scost_comm (E : Finset (Finset V)) (A B : Finset V) : scost E A B = scost E B A :=
  add_comm _ _

theorem OptSplit.symm (ho : OptSplit E h A B) : OptSplit E h B A :=
  ⟨ho.1.symm, fun h' A' B' hs => by rw [scost_comm]; exact ho.2 h' A' B' hs⟩

theorem Split.notMem_left (hs : Split E h A B) : h ∉ A := fun hA =>
  (mem_erase.mp (hs.2.1 ▸ mem_union_left B hA)).1 rfl

theorem Split.notMem_right (hs : Split E h A B) : h ∉ B := hs.symm.notMem_left

theorem Split.insert_union (hs : Split E h A B) : insert h A ∪ B = verts E := by
  rw [Finset.insert_union, hs.2.1, insert_erase hs.1]

/-- A split shows that its hole is removable for four colours. -/
theorem Split.rem (hs : Split E h A B) : Rem E 4 h := by
  refine hcol_add (a := 2) (b := 2) (X := A) (Y := B) (hs.2.2.2.1.mono ?_) (hs.2.2.2.2.mono ?_)
    ?_ hs.2.2.1 (by norm_num)
  · exact fun e he => mem_inside.mpr ⟨(mem_del.mp (mem_inside.mp he).1).1, (mem_inside.mp he).2⟩
  · exact fun e he => mem_inside.mpr ⟨(mem_del.mp (mem_inside.mp he).1).1, (mem_inside.mp he).2⟩
  · intro e he x hx
    rw [hs.2.1]
    obtain ⟨heE, hhe⟩ := mem_del.mp he
    exact mem_erase.mpr ⟨fun hxh => hhe (hxh ▸ hx), subset_verts heE hx⟩

/-- If `E` is not 4-colourable, the side `A` together with the hole is not 2-colourable. -/
theorem Split.not_hcol_side (hE : ¬ HCol E 4) (hs : Split E h A B) :
    ¬ HCol (inside E (insert h A)) 2 := by
  intro hc
  refine hE (hcol_add (a := 2) (b := 2) hc hs.2.2.2.2 ?_ ?_ (by norm_num))
  · intro e he
    rw [hs.insert_union]
    exact subset_verts he
  · rw [disjoint_insert_left]
    exact ⟨hs.notMem_right, hs.2.2.1⟩

theorem Split.rem_side (hs : Split E h A B) : Rem (inside E (insert h A)) 2 h := by
  unfold Rem
  rw [del_inside, erase_insert hs.notMem_left]
  exact hs.2.2.2.1

/-- The hole lies in at least two edges inside `A + h`. -/
theorem Split.two_le_side (hwf : WF E) (hE : ¬ HCol E 4) (hs : Split E h A B) :
    2 ≤ hdeg (inside E (insert h A)) h :=
  le_hdeg_of_rem (hwf.mono (inside_subset _ _)) (hs.not_hcol_side hE) hs.rem_side

/-- The two sides use different edges at the hole. -/
theorem Split.side_add_le (hwf : WF E) (hs : Split E h A B) :
    hdeg (inside E (insert h A)) h + hdeg (inside E (insert h B)) h ≤ hdeg E h := by
  unfold hdeg
  rw [← card_union_of_disjoint]
  · refine card_le_card ?_
    intro e he
    rcases mem_union.mp he with h1 | h1
    · exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp h1).1).1, (mem_filter.mp h1).2⟩
    · exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp h1).1).1, (mem_filter.mp h1).2⟩
  · rw [disjoint_left]
    intro e h1 h2
    have hA := (mem_inside.mp (mem_filter.mp h1).1).2
    have hB := (mem_inside.mp (mem_filter.mp h2).1).2
    have heE := (mem_inside.mp (mem_filter.mp h1).1).1
    have hsub : e ⊆ {h} := by
      intro x hx
      rw [mem_singleton]
      by_contra hne
      exact disjoint_left.mp hs.2.2.1 ((mem_insert.mp (hA hx)).resolve_left hne)
        ((mem_insert.mp (hB hx)).resolve_left hne)
    have := card_le_card hsub
    have := hwf e heE
    simp at *
    omega

/-- Moving the hole inside `A + h`. -/
theorem Split.move (hE : ¬ HCol E 4) (hwf : WF E) (hs : Split E h A B) {u : V}
    (hu : Rem (inside E (insert h A)) 2 u) :
    u ∈ insert h A ∧ Split E u ((insert h A).erase u) B := by
  have hpos : 0 < hdeg (inside E (insert h A)) u :=
    lt_of_lt_of_le (by norm_num)
      (le_hdeg_of_rem (hwf.mono (inside_subset _ _)) (hs.not_hcol_side hE) hu)
  obtain ⟨e, he, hue⟩ := mem_verts.mp (hdeg_pos_iff.mp hpos)
  have huJ : u ∈ insert h A := (mem_inside.mp he).2 hue
  have huB : u ∉ B := by
    intro hB
    rcases mem_insert.mp huJ with rfl | hA
    · exact hs.notMem_right hB
    · exact disjoint_left.mp hs.2.2.1 hA hB
  refine ⟨huJ, ?_, ?_, ?_, ?_, hs.2.2.2.2⟩
  · rw [← hs.insert_union]
    exact mem_union_left _ huJ
  · rw [← hs.insert_union, erase_union_distrib, erase_eq_of_notMem huB]
  · rw [disjoint_left]
    intro x hx hxB
    rcases mem_insert.mp (mem_erase.mp hx).2 with rfl | hxA
    · exact hs.notMem_right hxB
    · exact disjoint_left.mp hs.2.2.1 hxA hxB
  · rw [← del_inside]
    exact hu

theorem scost_move (hs : Split E h A B) (u : V) :
    scost E ((insert h A).erase u) B + hdeg (inside E (insert h A)) u
      = scost E A B + hdeg (inside E (insert h A)) h := by
  have h1 := card_del_add_hdeg (inside E (insert h A)) u
  have h2 := card_del_add_hdeg (inside E (insert h A)) h
  rw [del_inside] at h1 h2
  rw [erase_insert hs.notMem_left] at h2
  unfold scost
  omega

end Split

section OptSplit

variable {E : Finset (Finset V)} {h : V} {A B : Finset V}

/-- At an optimal split, a vertex removable in `A + h` lies in no more edges inside `A + h` than
the hole. -/
theorem OptSplit.side_le (hE : ¬ HCol E 4) (hwf : WF E) (ho : OptSplit E h A B) {u : V}
    (hu : Rem (inside E (insert h A)) 2 u) :
    hdeg (inside E (insert h A)) u ≤ hdeg (inside E (insert h A)) h := by
  have h1 := ho.2 _ _ _ (ho.1.move hE hwf hu).2
  have h2 := scost_move ho.1 u
  omega

/-- If it lies in equally many, it is the hole of an optimal split with the same other side. -/
theorem OptSplit.move (hE : ¬ HCol E 4) (hwf : WF E) (ho : OptSplit E h A B) {u : V}
    (hu : Rem (inside E (insert h A)) 2 u)
    (heq : hdeg (inside E (insert h A)) u = hdeg (inside E (insert h A)) h) :
    OptSplit E u ((insert h A).erase u) B := by
  refine ⟨(ho.1.move hE hwf hu).2, fun h' A' B' hs' => ?_⟩
  have h1 := ho.2 h' A' B' hs'
  have h2 := scost_move ho.1 u
  omega

/-- Optimal splits exist as soon as some vertex is removable for four colours. -/
theorem exists_optSplit (hwf : WF E) (hE : ¬ HCol E 4) {v : V} (hv : Rem E 4 v) :
    ∃ h A B, OptSplit E h A B := by
  classical
  have hvV : v ∈ verts E :=
    hdeg_pos_iff.mp (lt_of_lt_of_le (by norm_num) (le_hdeg_of_rem hwf hE hv))
  obtain ⟨X, Y, hXY, hdis, hX, hY⟩ :=
    hcol_split (a := 2) (b := 2) (by norm_num) (by norm_num) hv ((verts E).erase v)
  have hsub : ∀ Z : Finset V, Z ⊆ (verts E).erase v → inside E Z ⊆ inside (del E v) Z := by
    intro Z hZ e he
    obtain ⟨heE, heZ⟩ := mem_inside.mp he
    exact mem_inside.mpr ⟨mem_del.mpr ⟨heE, fun hve => (mem_erase.mp (hZ (heZ hve))).1 rfl⟩, heZ⟩
  have hs : Split E v X Y := ⟨hvV, hXY, hdis,
    hX.mono (hsub X (hXY ▸ subset_union_left)), hY.mono (hsub Y (hXY ▸ subset_union_right))⟩
  let s : Finset (V × Finset V × Finset V) :=
    ((verts E) ×ˢ ((verts E).powerset ×ˢ (verts E).powerset)).filter
      fun t => Split E t.1 t.2.1 t.2.2
  have hmem : ∀ h' A' B', Split E h' A' B' → (h', A', B') ∈ s := by
    intro h' A' B' hs'
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hs'.1, mem_product.mpr ⟨?_, ?_⟩⟩, hs'⟩
    · exact mem_powerset.mpr fun x hx =>
        (mem_erase.mp (hs'.2.1 ▸ mem_union_left _ hx)).2
    · exact mem_powerset.mpr fun x hx =>
        (mem_erase.mp (hs'.2.1 ▸ mem_union_right _ hx)).2
  obtain ⟨t, ht, hmin⟩ := exists_min_image s (fun t => scost E t.2.1 t.2.2)
    ⟨(v, X, Y), hmem v X Y hs⟩
  exact ⟨t.1, t.2.1, t.2.2, (mem_filter.mp ht).2,
    fun h' A' B' hs' => hmin (h', A', B') (hmem h' A' B' hs')⟩

end OptSplit

end BK9.Hyper

end

/-! ## Hyper.Mark -/

section
/-!
# Marks: tight sides of an optimal split (v3 note A-019 §1)

Let `F` be a family that is not 2-colourable, in which every vertex removable for two colours lies
in at most two edges.  Its *mark* `markOf F` is the set of those removable vertices.

* `markOf_hdeg`: every vertex of the mark lies in exactly two edges of `F`.
* `markOf_closed`: every edge of `F` through the mark lies inside the mark.
* `markOf_ordinary`: every such edge has exactly two vertices.

So the mark carries a 2-regular ordinary graph that is not 2-colourable, while deleting any of
its vertices leaves `F` 2-colourable.  The notes call it an ordinary odd cycle; the classification
as a cycle is not needed.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

open Classical in
/-- The vertices of `F` removable for two colours. -/
noncomputable def markOf (F : Finset (Finset V)) : Finset V :=
  (verts F).filter fun u => Rem F 2 u

/-- Among three edges through a vertex of degree at most two, two coincide. -/
theorem three_edges {F : Finset (Finset V)} {u : V} (hd : hdeg F u ≤ 2) {e₁ e₂ e₃ : Finset V}
    (h₁ : e₁ ∈ F) (h₂ : e₂ ∈ F) (h₃ : e₃ ∈ F) (u₁ : u ∈ e₁) (u₂ : u ∈ e₂) (u₃ : u ∈ e₃) :
    e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃ := by
  by_contra hne
  push Not at hne
  have hsub : ({e₁, e₂, e₃} : Finset (Finset V)) ⊆ F.filter fun e => u ∈ e := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨h₁, u₁⟩
    · exact mem_filter.mpr ⟨h₂, u₂⟩
    · exact mem_filter.mpr ⟨h₃, u₃⟩
  have h3 : ({e₁, e₂, e₃} : Finset (Finset V)).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using hne.2.2
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne.1, hne.2.1⟩
  have := card_le_card hsub
  unfold hdeg at hd
  omega

/-- A two-element set containing `u` is `{u, a}` for some `a ≠ u`. -/
theorem eq_pair_of_card_two {e : Finset V} {u : V} (h : e.card = 2) (hu : u ∈ e) :
    ∃ a, a ≠ u ∧ e = {u, a} := by
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp h
  rcases mem_insert.mp hu with rfl | hu'
  · exact ⟨q, hpq.symm, rfl⟩
  · rw [mem_singleton] at hu'
    subst hu'
    exact ⟨p, hpq, pair_comm _ _⟩

section Mark

variable {F : Finset (Finset V)}

theorem mem_markOf (hwf : WF F) (hF : ¬ HCol F 2) {u : V} : u ∈ markOf F ↔ Rem F 2 u := by
  simp only [markOf, mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact hdeg_pos_iff.mp (lt_of_lt_of_le (by norm_num) (le_hdeg_of_rem hwf hF h))

theorem markOf_hdeg (hwf : WF F) (hF : ¬ HCol F 2) (hopt : ∀ u, Rem F 2 u → hdeg F u ≤ 2)
    {u : V} (hu : u ∈ markOf F) : hdeg F u = 2 :=
  le_antisymm (hopt u ((mem_markOf hwf hF).mp hu))
    (le_hdeg_of_rem hwf hF ((mem_markOf hwf hF).mp hu))

theorem markOf_closed (hwf : WF F) (hF : ¬ HCol F 2) (hopt : ∀ u, Rem F 2 u → hdeg F u ≤ 2)
    {e : Finset V} (he : e ∈ F) {u : V} (hue : u ∈ e) (hu : u ∈ markOf F) : e ⊆ markOf F := by
  intro w hw
  by_cases hwu : w = u
  · exact hwu ▸ hu
  · have hr := (mem_markOf hwf hF).mp hu
    exact (mem_markOf hwf hF).mpr (rem_of_edge hwf hF hr (hopt u hr) he hue hw hwu)

theorem markOf_ordinary (hwf : WF F) (hF : ¬ HCol F 2) (hopt : ∀ u, Rem F 2 u → hdeg F u ≤ 2)
    {e : Finset V} (he : e ∈ F) {u : V} (hue : u ∈ e) (hu : u ∈ markOf F) : e.card = 2 := by
  classical
  let FM : Finset (Finset V) := F.filter fun g => ∃ w ∈ g, w ∈ markOf F
  have hFM : FM ⊆ F := filter_subset _ _
  have hsubM : ∀ g ∈ FM, g ⊆ markOf F := by
    intro g hg
    obtain ⟨hgF, w, hwg, hw⟩ := mem_filter.mp hg
    exact markOf_closed hwf hF hopt hgF hwg hw
  refine ordinary_of_critical (F := FM) (hwf.mono hFM) ?_ ?_ ?_ e (mem_filter.mpr ⟨he, u, hue, hu⟩)
  · intro v
    by_cases hv : v ∈ markOf F
    · exact (hdeg_mono hFM v).trans (markOf_hdeg hwf hF hopt hv).le
    · have : FM.filter (fun g => v ∈ g) = ∅ := by
        rw [filter_eq_empty_iff]
        intro g hg hvg
        exact hv (hsubM g hg hvg)
      unfold hdeg
      rw [this]
      simp
  · intro hc
    obtain ⟨c₁, h11, h12⟩ := hc
    obtain ⟨c₂, h21, h22⟩ := (mem_markOf hwf hF).mp hu
    refine hF ⟨fun v => if v ∈ markOf F then c₁ v else c₂ v, fun v => ?_, fun g hg => ?_⟩
    · by_cases hv : v ∈ markOf F
      · simp only [hv, ite_true]
        exact h11 v
      · simp only [hv, ite_false]
        exact h21 v
    · by_cases hgM : ∃ w ∈ g, w ∈ markOf F
      · have hgFM : g ∈ FM := mem_filter.mpr ⟨hg, hgM⟩
        obtain ⟨a, ha, b, hb, hab⟩ := h12 g hgFM
        refine ⟨a, ha, b, hb, ?_⟩
        simp only [hsubM g hgFM ha, hsubM g hgFM hb, ite_true]
        exact hab
      · push Not at hgM
        have hug : u ∉ g := fun h => hgM u h hu
        obtain ⟨a, ha, b, hb, hab⟩ := h22 g (mem_del.mpr ⟨hg, hug⟩)
        refine ⟨a, ha, b, hb, ?_⟩
        simp only [hgM a ha, hgM b hb, ite_false]
        exact hab
  · intro v hv
    obtain ⟨g, hg, hvg⟩ := mem_verts.mp hv
    have hvM : v ∈ markOf F := hsubM g hg hvg
    refine ((mem_markOf hwf hF).mp hvM).mono ?_
    intro g' hg'
    exact mem_del.mpr ⟨hFM (mem_del.mp hg').1, (mem_del.mp hg').2⟩

/-- The two edges through a vertex of the mark. -/
theorem markOf_pair (hwf : WF F) (hF : ¬ HCol F 2) (hopt : ∀ u, Rem F 2 u → hdeg F u ≤ 2)
    {u : V} (hu : u ∈ markOf F) :
    ∃ a b, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ a ∈ markOf F ∧ b ∈ markOf F ∧
      ({u, a} : Finset V) ∈ F ∧ ({u, b} : Finset V) ∈ F ∧
      ∀ e ∈ F, u ∈ e → e = {u, a} ∨ e = {u, b} := by
  have h2 := markOf_hdeg hwf hF hopt hu
  obtain ⟨e₁, e₂, hne, heq⟩ := card_eq_two.mp h2
  have hm₁ : e₁ ∈ F.filter fun e => u ∈ e := heq ▸ mem_insert_self _ _
  have hm₂ : e₂ ∈ F.filter fun e => u ∈ e := heq ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨h₁, u₁⟩ := mem_filter.mp hm₁
  obtain ⟨h₂, u₂⟩ := mem_filter.mp hm₂
  obtain ⟨a, hau, rfl⟩ := eq_pair_of_card_two (markOf_ordinary hwf hF hopt h₁ u₁ hu) u₁
  obtain ⟨b, hbu, rfl⟩ := eq_pair_of_card_two (markOf_ordinary hwf hF hopt h₂ u₂ hu) u₂
  refine ⟨a, b, fun h => hne (h ▸ rfl), hau, hbu,
    markOf_closed hwf hF hopt h₁ u₁ hu (by simp),
    markOf_closed hwf hF hopt h₂ u₂ hu (by simp), h₁, h₂, fun e he hue => ?_⟩
  have : e ∈ F.filter fun e => u ∈ e := mem_filter.mpr ⟨he, hue⟩
  rw [heq] at this
  simpa using this

end Mark

end BK9.Hyper

end

/-! ## Hyper.Low -/

section
/-!
# Low holes (v3 note A-019 §1)

`Ctx E` collects the hypotheses of the four-colour lemma.  A vertex is *low* if it is removable
of degree four.  At an optimal split whose hole is low, both sides are tight, every edge at the
hole is ordinary and lies in one of the two sides, and each side carries a mark.

* `LowSplit.tight`, `LowSplit.edge`, `LowSplit.edge_card`, `LowSplit.nbr`.
* `OptSplit.move_smark`, `rem_of_mem_smark`: vertices of a mark can become the hole and are
  removable in `E`.
* `exists_low_edge`: every mark has two adjacent low vertices.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- The hypotheses of the four-colour lemma (A-019 §1). -/
structure Ctx (E : Finset (Finset V)) : Prop where
  wf : WF E
  ncol : ¬ HCol E 4
  deg5 : ∀ v, Rem E 4 v → hdeg E v ≤ 5
  ind : ∀ u v, Rem E 4 u → Rem E 4 v → hdeg E u = 5 → hdeg E v = 5 → ¬ OAdj E u v

/-- Removable of degree four. -/
def Low (E : Finset (Finset V)) (v : V) : Prop := Rem E 4 v ∧ hdeg E v = 4

/-- An optimal split whose hole is low. -/
def LowSplit (E : Finset (Finset V)) (x : V) (A B : Finset V) : Prop :=
  OptSplit E x A B ∧ hdeg E x = 4

/-- The mark on the side `A` of a split with hole `x`. -/
noncomputable def smark (E : Finset (Finset V)) (x : V) (A : Finset V) : Finset V :=
  markOf (inside E (insert x A))

variable {E : Finset (Finset V)} {x : V} {A B : Finset V}

theorem Ctx.four_le (hC : Ctx E) {v : V} (hv : Rem E 4 v) : 4 ≤ hdeg E v :=
  le_hdeg_of_rem hC.wf hC.ncol hv

theorem Ctx.wf_side (hC : Ctx E) (X : Finset V) : WF (inside E X) :=
  hC.wf.mono (inside_subset E X)

/-- The edges at the hole inside the two sides are different. -/
theorem Split.side_disjoint (hwf : WF E) (hs : Split E x A B) {e : Finset V} (he : e ∈ E)
    (hA : e ⊆ insert x A) (hB : e ⊆ insert x B) : False := by
  have hsub : e ⊆ {x} := by
    intro w hw
    rw [mem_singleton]
    by_contra hne
    exact disjoint_left.mp hs.2.2.1 ((mem_insert.mp (hA hw)).resolve_left hne)
      ((mem_insert.mp (hB hw)).resolve_left hne)
  have h1 := card_le_card hsub
  have h2 := hwf e he
  rw [card_singleton] at h1
  omega

section Tight

variable (hC : Ctx E) (ho : OptSplit E x A B) (hT : hdeg (inside E (insert x A)) x = 2)

include hC ho hT in
theorem OptSplit.sideOpt :
    ∀ u, Rem (inside E (insert x A)) 2 u → hdeg (inside E (insert x A)) u ≤ 2 :=
  fun _ hu => hT ▸ ho.side_le hC.ncol hC.wf hu

include hC ho in
theorem self_mem_smark : x ∈ smark E x A :=
  (mem_markOf (hC.wf_side _) (ho.1.not_hcol_side hC.ncol)).mpr ho.1.rem_side

theorem smark_subset : smark E x A ⊆ insert x A := by
  intro u hu
  have hv : u ∈ verts (inside E (insert x A)) := by
    simp only [smark, markOf, mem_filter] at hu
    exact hu.1
  obtain ⟨e, he, hue⟩ := mem_verts.mp hv
  exact (mem_inside.mp he).2 hue

include hC ho hT in
theorem smark_hdeg {u : V} (hu : u ∈ smark E x A) : hdeg (inside E (insert x A)) u = 2 :=
  markOf_hdeg (hC.wf_side _) (ho.1.not_hcol_side hC.ncol) (ho.sideOpt hC hT) hu

include hC ho hT in
theorem smark_closed {e : Finset V} (he : e ∈ E) (heA : e ⊆ insert x A) {u : V} (hue : u ∈ e)
    (hu : u ∈ smark E x A) : e ⊆ smark E x A :=
  markOf_closed (hC.wf_side _) (ho.1.not_hcol_side hC.ncol) (ho.sideOpt hC hT)
    (mem_inside.mpr ⟨he, heA⟩) hue hu

include hC ho hT in
theorem smark_ordinary {e : Finset V} (he : e ∈ E) (heA : e ⊆ insert x A) {u : V} (hue : u ∈ e)
    (hu : u ∈ smark E x A) : e.card = 2 :=
  markOf_ordinary (hC.wf_side _) (ho.1.not_hcol_side hC.ncol) (ho.sideOpt hC hT)
    (mem_inside.mpr ⟨he, heA⟩) hue hu

include hC ho hT in
/-- A vertex of the mark is the hole of an optimal split with the same other side. -/
theorem OptSplit.move_smark {u : V} (hu : u ∈ smark E x A) :
    OptSplit E u ((insert x A).erase u) B :=
  ho.move hC.ncol hC.wf ((mem_markOf (hC.wf_side _) (ho.1.not_hcol_side hC.ncol)).mp hu)
    (by rw [smark_hdeg hC ho hT hu, hT])

include hC ho hT in
theorem rem_of_mem_smark {u : V} (hu : u ∈ smark E x A) : Rem E 4 u :=
  (ho.move_smark hC hT hu).1.rem

include hC ho hT in
theorem hdeg_of_mem_smark {u : V} (hu : u ∈ smark E x A) : hdeg E u = 4 ∨ hdeg E u = 5 := by
  have h1 := hC.four_le (rem_of_mem_smark hC ho hT hu)
  have h2 := hC.deg5 u (rem_of_mem_smark hC ho hT hu)
  omega

theorem smark_move_eq {u : V} (hu : u ∈ insert x A) :
    smark E u ((insert x A).erase u) = smark E x A := by
  unfold smark
  rw [insert_erase hu]

include hC ho hT in
theorem tight_move {u : V} (hu : u ∈ smark E x A) :
    hdeg (inside E (insert u ((insert x A).erase u))) u = 2 := by
  rw [insert_erase (smark_subset hu)]
  exact smark_hdeg hC ho hT hu

include hC ho hT in
/-- **Every mark has two adjacent lows** (otherwise highs against lows is a 2-colouring). -/
theorem exists_low_edge :
    ∃ u v, u ∈ smark E x A ∧ v ∈ smark E x A ∧ Low E u ∧ Low E v ∧ u ≠ v ∧
      ({u, v} : Finset V) ∈ E := by
  by_contra hno
  push Not at hno
  have hwfA := hC.wf_side (insert x A)
  have hFA := ho.1.not_hcol_side hC.ncol
  obtain ⟨c₂, h21, h22⟩ := ho.1.rem_side
  refine hFA ⟨fun v => if v ∈ smark E x A then (if hdeg E v = 5 then 1 else 0) else c₂ v,
    fun v => ?_, fun g hg => ?_⟩
  · by_cases hv : v ∈ smark E x A
    · simp only [hv, ite_true]
      split_ifs <;> norm_num
    · simp only [hv, ite_false]
      exact h21 v
  · obtain ⟨hgE, hgA⟩ := mem_inside.mp hg
    by_cases hgM : ∃ w ∈ g, w ∈ smark E x A
    · obtain ⟨w, hwg, hw⟩ := hgM
      have hsub := smark_closed hC ho hT hgE hgA hwg hw
      obtain ⟨a, haw, rfl⟩ := eq_pair_of_card_two (smark_ordinary hC ho hT hgE hgA hwg hw) hwg
      have ha : a ∈ smark E x A := hsub (by simp)
      refine ⟨w, by simp, a, by simp, ?_⟩
      simp only [hw, ha, ite_true]
      have hrw := rem_of_mem_smark hC ho hT hw
      have hra := rem_of_mem_smark hC ho hT ha
      rcases hdeg_of_mem_smark hC ho hT hw with h4 | h5 <;>
        rcases hdeg_of_mem_smark hC ho hT ha with h4' | h5'
      · exact absurd hgE (hno w a hw ha ⟨hrw, h4⟩ ⟨hra, h4'⟩ haw.symm)
      · simp [h4, h5']
      · simp [h5, h4']
      · exact absurd ⟨haw.symm, hgE⟩ (hC.ind w a hrw hra h5 h5')
    · push Not at hgM
      have hxg : x ∉ g := fun h => hgM x h (self_mem_smark hC ho)
      obtain ⟨a, ha, b, hb, hab⟩ := h22 g (mem_del.mpr ⟨hg, hxg⟩)
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [hgM a ha, hgM b hb, ite_false]
      exact hab

end Tight

section LowSplit

variable (hC : Ctx E) (hl : LowSplit E x A B)

theorem LowSplit.symm (hl : LowSplit E x A B) : LowSplit E x B A := ⟨hl.1.symm, hl.2⟩

include hC hl in
theorem LowSplit.tight : hdeg (inside E (insert x A)) x = 2 := by
  have h1 := hl.1.1.two_le_side hC.wf hC.ncol
  have h2 := hl.1.1.symm.two_le_side hC.wf hC.ncol
  have h3 := hl.1.1.side_add_le hC.wf
  have h4 := hl.2
  omega

include hl in
theorem LowSplit.low : Low E x := ⟨hl.1.1.rem, hl.2⟩

include hC hl in
/-- Every edge at a low hole lies inside one of the two sides. -/
theorem LowSplit.edge {e : Finset V} (he : e ∈ E) (hx : x ∈ e) :
    e ⊆ insert x A ∨ e ⊆ insert x B := by
  by_contra hno
  push Not at hno
  have hTA := hl.tight hC
  have hTB := hl.symm.tight hC
  have hdis : Disjoint ((inside E (insert x A)).filter fun e => x ∈ e)
      ((inside E (insert x B)).filter fun e => x ∈ e) := by
    rw [disjoint_left]
    intro g h1 h2
    exact hl.1.1.side_disjoint hC.wf (mem_inside.mp (mem_filter.mp h1).1).1
      (mem_inside.mp (mem_filter.mp h1).1).2 (mem_inside.mp (mem_filter.mp h2).1).2
  have hsub : insert e (((inside E (insert x A)).filter fun e => x ∈ e) ∪
      ((inside E (insert x B)).filter fun e => x ∈ e)) ⊆ E.filter fun e => x ∈ e := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact mem_filter.mpr ⟨he, hx⟩
    · rcases mem_union.mp hg with h | h
      · exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
  have hnot : e ∉ ((inside E (insert x A)).filter fun e => x ∈ e) ∪
      ((inside E (insert x B)).filter fun e => x ∈ e) := by
    intro h
    rcases mem_union.mp h with h | h
    · exact hno.1 (mem_inside.mp (mem_filter.mp h).1).2
    · exact hno.2 (mem_inside.mp (mem_filter.mp h).1).2
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hnot, card_union_of_disjoint hdis] at hcard
  unfold hdeg at hTA hTB
  have := hl.2
  unfold hdeg at this
  omega

include hC hl in
theorem LowSplit.edge_card {e : Finset V} (he : e ∈ E) (hx : x ∈ e) : e.card = 2 := by
  rcases hl.edge hC he hx with h | h
  · exact smark_ordinary hC hl.1 (hl.tight hC) he h hx (self_mem_smark hC hl.1)
  · exact smark_ordinary hC hl.1.symm (hl.symm.tight hC) he h hx (self_mem_smark hC hl.1.symm)

include hC hl in
/-- A neighbour of a low hole lies on the mark of its side. -/
theorem LowSplit.nbr {a : V} (ha : ({x, a} : Finset V) ∈ E) (hax : a ≠ x) :
    (a ∈ A ∧ a ∈ smark E x A) ∨ (a ∈ B ∧ a ∈ smark E x B) := by
  have hxe : x ∈ ({x, a} : Finset V) := by simp
  have hae : a ∈ ({x, a} : Finset V) := by simp
  rcases hl.edge hC ha hxe with h | h
  · exact Or.inl ⟨(mem_insert.mp (h hae)).resolve_left hax,
      smark_closed hC hl.1 (hl.tight hC) ha h hxe (self_mem_smark hC hl.1) hae⟩
  · exact Or.inr ⟨(mem_insert.mp (h hae)).resolve_left hax,
      smark_closed hC hl.1.symm (hl.symm.tight hC) ha h hxe (self_mem_smark hC hl.1.symm) hae⟩

end LowSplit

/-- A low vertex of a mark is the hole of a low split with the same other side. -/
theorem LowSplit.of_smark (hC : Ctx E) (ho : OptSplit E x A B)
    (hT : hdeg (inside E (insert x A)) x = 2) {u : V} (hu : u ∈ smark E x A)
    (hlow : hdeg E u = 4) : LowSplit E u ((insert x A).erase u) B :=
  ⟨ho.move_smark hC hT hu, hlow⟩

end BK9.Hyper

end

/-! ## Hyper.K5Minus -/

section
/-!
# Interface for the returning argument (v3 note A-019 §1, via A-014 §4)

* `mark_both_nbrs`: a nonempty part `I` of a mark that is closed except at one vertex `h ∉ I`
  contains both neighbours of `h`.  (If it contained neither, the mark would split; if exactly one,
  flipping the two colours on `I` would free a colour at `h`.)
* `RetInput E`: what the walk produces.  A low split `(x, A, B)`, the two neighbours `z, z'` of
  `x` on the mark of `A` with `z` low, and a low `y` on the side `B` adjacent to `z` and `z'`.
* `K5Minus E l₁ l₂ l₃ p q`: three pairwise adjacent lows, each adjacent to the two highs `p, q`.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- Let `I` be a nonempty set of vertices of the mark of `F`, not containing the mark vertex `h`,
such that every edge of `F` that meets `I` and avoids `h` lies inside `I`.  Then every neighbour
of `h` lies in `I`. -/
theorem mark_both_nbrs {F : Finset (Finset V)} (hwf : WF F) (hF : ¬ HCol F 2)
    (hopt : ∀ u, Rem F 2 u → hdeg F u ≤ 2) {h : V} (hh : h ∈ markOf F) {I : Finset V}
    (hI : I ⊆ markOf F) (hhI : h ∉ I) (hne : I.Nonempty)
    (hcl : ∀ e ∈ F, h ∉ e → (∃ u ∈ e, u ∈ I) → e ⊆ I) {a : V}
    (ha : ({h, a} : Finset V) ∈ F) (hah : a ≠ h) : a ∈ I := by
  obtain ⟨p, q, hpq, hph, hqh, -, -, hp, hq, hall⟩ := markOf_pair hwf hF hopt hh
  obtain ⟨c, hc1, hc2⟩ := (mem_markOf hwf hF).mp hh
  -- the two neighbours of `h` have different colours in every colouring of `F - h`
  have hdiff : ∀ c : V → ℕ, (∀ v, c v < 2) →
      (∀ e ∈ del F h, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y) → c p ≠ c q := by
    intro c hc1 hc2 heq
    have hlt : 1 - c p < 2 := by omega
    refine hF (hcol_of_free hc1 hc2 hlt fun e he hhe => ?_)
    rcases hall e he hhe with rfl | rfl
    · exact ⟨p, by simp, hph, by have := hc1 p; omega⟩
    · exact ⟨q, by simp, hqh, by have := hc1 p; have := hc1 q; omega⟩
  -- neither neighbour in `I`: the mark splits
  have hsome : p ∈ I ∨ q ∈ I := by
    by_contra hnone
    push Not at hnone
    obtain ⟨w, hw⟩ := hne
    obtain ⟨c₂, h21, h22⟩ := (mem_markOf hwf hF).mp (hI hw)
    have hclosed : ∀ e ∈ F, (∃ u ∈ e, u ∈ I) → e ⊆ I := by
      intro e he hmeet
      refine hcl e he (fun hhe => ?_) hmeet
      obtain ⟨u, hue, hu⟩ := hmeet
      rcases hall e he hhe with rfl | rfl
      · rcases mem_insert.mp hue with rfl | h'
        · exact hhI hu
        · exact hnone.1 (mem_singleton.mp h' ▸ hu)
      · rcases mem_insert.mp hue with rfl | h'
        · exact hhI hu
        · exact hnone.2 (mem_singleton.mp h' ▸ hu)
    refine hF ⟨fun v => if v ∈ I then c v else c₂ v, fun v => ?_, fun e he => ?_⟩
    · by_cases hv : v ∈ I
      · simp only [hv, ite_true]; exact hc1 v
      · simp only [hv, ite_false]; exact h21 v
    · by_cases hmeet : ∃ u ∈ e, u ∈ I
      · have hsub := hclosed e he hmeet
        have hhe : h ∉ e := fun hhe => hhI (hsub hhe)
        obtain ⟨x, hx, y, hy, hxy⟩ := hc2 e (mem_del.mpr ⟨he, hhe⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        simp only [hsub hx, hsub hy, ite_true]
        exact hxy
      · push Not at hmeet
        have hwe : w ∉ e := fun hwe => hmeet w hwe hw
        obtain ⟨x, hx, y, hy, hxy⟩ := h22 e (mem_del.mpr ⟨he, hwe⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        simp only [hmeet x hx, hmeet y hy, ite_false]
        exact hxy
  -- exactly one neighbour in `I`: flip the colours on `I`
  have hboth : p ∈ I ∧ q ∈ I := by
    by_contra hnot
    have hflip : ∀ e ∈ del F h, ∃ x ∈ e, ∃ y ∈ e,
        (if x ∈ I then 1 - c x else c x) ≠ (if y ∈ I then 1 - c y else c y) := by
      intro e he
      obtain ⟨heF, hhe⟩ := mem_del.mp he
      obtain ⟨x, hx, y, hy, hxy⟩ := hc2 e he
      refine ⟨x, hx, y, hy, ?_⟩
      by_cases hmeet : ∃ u ∈ e, u ∈ I
      · have hsub := hcl e heF hhe hmeet
        simp only [hsub hx, hsub hy, ite_true]
        have := hc1 x
        have := hc1 y
        omega
      · push Not at hmeet
        simp only [hmeet x hx, hmeet y hy, ite_false]
        exact hxy
    have hbd : ∀ v, (if v ∈ I then 1 - c v else c v) < 2 := by
      intro v
      have := hc1 v
      split_ifs <;> omega
    have h1 := hdiff c hc1 hc2
    have h2 := hdiff (fun v => if v ∈ I then 1 - c v else c v) hbd hflip
    have hp1 := hc1 p
    have hq1 := hc1 q
    rcases hsome with hpI | hqI
    · have hqI : q ∉ I := fun hqI => hnot ⟨hpI, hqI⟩
      simp only [hpI, hqI, ite_true, ite_false] at h2
      omega
    · have hpI : p ∉ I := fun hpI => hnot ⟨hpI, hqI⟩
      simp only [hpI, hqI, ite_true, ite_false] at h2
      omega
  have hmem : ({h, a} : Finset V) = {h, p} ∨ ({h, a} : Finset V) = {h, q} := hall _ ha (by simp)
  have haux : ∀ r : V, ({h, a} : Finset V) = {h, r} → a = r := by
    intro r hr
    have : a ∈ ({h, r} : Finset V) := hr ▸ (by simp)
    rcases mem_insert.mp this with h' | h'
    · exact absurd h' hah
    · exact mem_singleton.mp h'
  rcases hmem with h' | h'
  · exact haux p h' ▸ hboth.1
  · exact haux q h' ▸ hboth.2

/-- **Output of the walk.**  A low split `(x, A, B)`; the two neighbours `z, z'` of `x` on the
mark of the side `A`, with `z` low; and a low vertex `y` of the side `B` adjacent to both. -/
def RetInput (E : Finset (Finset V)) : Prop :=
  ∃ x A B z z' y, LowSplit E x A B ∧
    z ∈ smark E x A ∧ Low E z ∧ z ≠ x ∧ ({x, z} : Finset V) ∈ E ∧
    z' ∈ smark E x A ∧ z' ≠ x ∧ z' ≠ z ∧ ({x, z'} : Finset V) ∈ E ∧
    Low E y ∧ y ∈ B ∧ ({y, z} : Finset V) ∈ E ∧ ({y, z'} : Finset V) ∈ E

/-- `K₅` minus an edge: lows `l₁, l₂, l₃` pairwise adjacent, each adjacent to the removable
degree-five vertices `p ≠ q`. -/
def K5Minus (E : Finset (Finset V)) (l₁ l₂ l₃ p q : V) : Prop :=
  Low E l₁ ∧ Low E l₂ ∧ Low E l₃ ∧ Rem E 4 p ∧ hdeg E p = 5 ∧ Rem E 4 q ∧ hdeg E q = 5 ∧ p ≠ q ∧
    ({l₁, l₂} : Finset V) ∈ E ∧ ({l₁, l₃} : Finset V) ∈ E ∧ ({l₂, l₃} : Finset V) ∈ E ∧
    ({l₁, p} : Finset V) ∈ E ∧ ({l₂, p} : Finset V) ∈ E ∧ ({l₃, p} : Finset V) ∈ E ∧
    ({l₁, q} : Finset V) ∈ E ∧ ({l₂, q} : Finset V) ∈ E ∧ ({l₃, q} : Finset V) ∈ E

end BK9.Hyper

end
