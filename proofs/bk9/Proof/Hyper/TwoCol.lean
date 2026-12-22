import Hyper.Basic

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
