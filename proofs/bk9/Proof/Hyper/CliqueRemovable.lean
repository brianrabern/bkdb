import Hyper.MatchDefs

/-!
# Five-cliques on the four-colour side are all-removable

* `clique_all_rem`: in a hypergraph satisfying `Ctx` with a removable vertex, every vertex of an
  ordinary five-clique is removable.
* `k5_all_removable`: for a selection `XSel E X`, a five-clique of the four-colour side
  `inside E (verts E \ X)` is a five-clique of `E` all of whose vertices are removable in `E`.

The argument.  Let `c` colour `F - d` with four colours.  The hole `d` lies in the clique `Q`
(`hole_mem_clique`), since otherwise `c` is injective on five vertices.  A mate `u` of `d` is
removable unless some edge through `d` avoiding `u` has all its other members coloured `c u`
(`mate_rem_or_bad`).  Two distinct mates cannot both have such an edge: together with the four
pairs `{d, u'}` that would be six edges through `d` (`two_bad_false`).  Hence some vertex of `Q`
is removable of degree four, and `rem_of_edge` trades the hole to every other vertex of `Q`.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- The two ends of an ordinary edge avoiding the hole `d` have different colours. -/
theorem pair_col {F : Finset (Finset V)} {d : V} {c : V → ℕ}
    (hc2 : ∀ e ∈ del F d, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) {u v : V}
    (h : ({u, v} : Finset V) ∈ F) (hu : u ≠ d) (hv : v ≠ d) : c u ≠ c v := by
  have hd : d ∉ ({u, v} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => hu h.symm, fun h => hv h.symm⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (mem_del.mpr ⟨h, hd⟩)
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst ha <;> subst hb
  · exact absurd rfl hab
  · exact hab
  · exact hab.symm
  · exact absurd rfl hab

/-- The hole of a four-colouring lies in every ordinary five-clique. -/
theorem hole_mem_clique {F : Finset (Finset V)} {d : V} {c : V → ℕ} (hc1 : ∀ v, c v < 4)
    (hc2 : ∀ e ∈ del F d, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) {Q : Finset V} (hQc : Q.card = 5)
    (hQ : OClique F Q) : d ∈ Q := by
  by_contra hd
  have hinj : Set.InjOn c (Q : Set V) := by
    intro u hu v hv huv
    by_contra hne
    exact pair_col hc2 (hQ u hu v hv hne) (fun h => hd (h ▸ hu)) (fun h => hd (h ▸ hv)) huv
  have h := card_le_card_of_injOn c (fun u _ => mem_range.mpr (hc1 u)) hinj
  rw [card_range, hQc] at h
  omega

/-- A vertex `u` other than the hole `d` is removable, unless some edge through `d` avoiding `u`
has all its members other than `d` coloured like `u`. -/
theorem mate_rem_or_bad {F : Finset (Finset V)} {k : ℕ} {d u : V} {c : V → ℕ}
    (hc1 : ∀ v, c v < k) (hc2 : ∀ e ∈ del F d, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    Rem F k u ∨ ∃ g ∈ F, d ∈ g ∧ u ∉ g ∧ ∀ w ∈ g, w ≠ d → c w = c u := by
  by_cases hbad : ∃ g ∈ F, d ∈ g ∧ u ∉ g ∧ ∀ w ∈ g, w ≠ d → c w = c u
  · exact Or.inr hbad
  · left
    push Not at hbad
    refine ⟨Function.update c d (c u), ?_, ?_⟩
    · intro x
      by_cases h : x = d
      · subst h
        rw [Function.update_self]
        exact hc1 u
      · rw [Function.update_of_ne h]
        exact hc1 x
    · intro g hg
      obtain ⟨hgF, hug⟩ := mem_del.mp hg
      by_cases hdg : d ∈ g
      · obtain ⟨w, hw, hwd, hwc⟩ := hbad g hgF hdg hug
        refine ⟨w, hw, d, hdg, ?_⟩
        rw [Function.update_of_ne hwd, Function.update_self]
        exact hwc
      · obtain ⟨x, hx, y, hy, hxy⟩ := hc2 g (mem_del.mpr ⟨hgF, hdg⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        rw [Function.update_of_ne (fun h : x = d => hdg (h ▸ hx)),
          Function.update_of_ne (fun h : y = d => hdg (h ▸ hy))]
        exact hxy

/-- Two distinct mates of the hole cannot both have a blocking edge: with the four pairs at the
hole that would be six edges through it. -/
theorem two_bad_false {F : Finset (Finset V)} (hwf : WF F) {d : V} {c : V → ℕ}
    (hc2 : ∀ e ∈ del F d, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) (hdd : hdeg F d ≤ 5) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique F Q) (hdQ : d ∈ Q) {u₁ u₂ : V} (h1Q : u₁ ∈ Q)
    (h2Q : u₂ ∈ Q) (h1d : u₁ ≠ d) (h2d : u₂ ≠ d) (h12 : u₁ ≠ u₂) {g₁ g₂ : Finset V}
    (hg₁ : g₁ ∈ F) (hdg₁ : d ∈ g₁) (hu₁ : u₁ ∉ g₁) (hall₁ : ∀ w ∈ g₁, w ≠ d → c w = c u₁)
    (hg₂ : g₂ ∈ F) (hdg₂ : d ∈ g₂) (hu₂ : u₂ ∉ g₂) (hall₂ : ∀ w ∈ g₂, w ≠ d → c w = c u₂) :
    False := by
  have hPc : ((Q.erase d).image fun u => ({d, u} : Finset V)).card = 4 := by
    rw [card_image_of_injOn, card_erase_of_mem hdQ, hQc]
    intro u hu v hv huv
    have huv' : ({d, u} : Finset V) = {d, v} := huv
    have hmem : u ∈ ({d, v} : Finset V) := by
      rw [← huv']
      simp
    rcases mem_insert.mp hmem with h | h
    · exact absurd h (ne_of_mem_erase hu)
    · exact mem_singleton.mp h
  have hnot : ∀ {u : V} {g : Finset V}, u ∈ Q → u ≠ d → u ∉ g →
      (∀ w ∈ g, w ≠ d → c w = c u) → g ∉ (Q.erase d).image fun u => ({d, u} : Finset V) := by
    intro u g huQ hud hug hall hgP
    obtain ⟨u', hu', rfl⟩ := mem_image.mp hgP
    obtain ⟨hu'd, hu'Q⟩ := mem_erase.mp hu'
    have hne : u' ≠ u := fun h => hug (by simp [h])
    exact pair_col hc2 (hQ u' hu'Q u huQ hne) hu'd hud (hall u' (by simp) hu'd)
  have hg12 : g₁ ≠ g₂ := by
    intro h
    obtain ⟨hp1, hp2⟩ := pick_spec (hwf g₁ hg₁) hdg₁
    have e1 := hall₁ _ hp1 hp2
    have e2 := hall₂ _ (h ▸ hp1) hp2
    exact pair_col hc2 (hQ u₁ h1Q u₂ h2Q h12) h1d h2d (e1.symm.trans e2)
  have hsub : insert g₁ (insert g₂ ((Q.erase d).image fun u => ({d, u} : Finset V))) ⊆
      F.filter fun e => d ∈ e := by
    intro g hg
    rcases mem_insert.mp hg with h | hg
    · exact mem_filter.mpr ⟨h ▸ hg₁, h ▸ hdg₁⟩
    rcases mem_insert.mp hg with h | hg
    · exact mem_filter.mpr ⟨h ▸ hg₂, h ▸ hdg₂⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
    obtain ⟨hud, huQ⟩ := mem_erase.mp hu
    exact mem_filter.mpr ⟨hQ d hdQ u huQ hud.symm, by simp⟩
  have hn1 : g₁ ∉ insert g₂ ((Q.erase d).image fun u => ({d, u} : Finset V)) := by
    simp only [mem_insert, not_or]
    exact ⟨hg12, hnot h1Q h1d hu₁ hall₁⟩
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hn1, card_insert_of_notMem (hnot h2Q h2d hu₂ hall₂), hPc] at hcard
  unfold hdeg at hdd
  omega

/-- In a hypergraph satisfying `Ctx` with a removable vertex, every vertex of an ordinary
five-clique is removable. -/
theorem clique_all_rem {F : Finset (Finset V)} (hC : Ctx F) (hd : ∃ d, Rem F 4 d)
    {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique F Q) : ∀ u ∈ Q, Rem F 4 u := by
  obtain ⟨d, hdr⟩ := hd
  obtain ⟨c, hc1, hc2⟩ := id hdr
  have hdQ : d ∈ Q := hole_mem_clique hc1 hc2 hQc hQ
  -- some vertex of `Q` is removable of degree four
  have hr : ∃ r ∈ Q, Rem F 4 r ∧ hdeg F r = 4 := by
    by_cases h4 : hdeg F d = 4
    · exact ⟨d, hdQ, hdr, h4⟩
    · have h5 : hdeg F d = 5 := by
        have h1 := hC.four_le hdr
        have h2 := hC.deg5 d hdr
        omega
      have hcd : 1 < (Q.erase d).card := by
        rw [card_erase_of_mem hdQ, hQc]
        norm_num
      obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := one_lt_card.mp hcd
      obtain ⟨h1d, h1Q⟩ := mem_erase.mp hu₁
      obtain ⟨h2d, h2Q⟩ := mem_erase.mp hu₂
      have key : ∀ u ∈ Q, u ≠ d → Rem F 4 u → ∃ r ∈ Q, Rem F 4 r ∧ hdeg F r = 4 := by
        intro u huQ hud hur
        refine ⟨u, huQ, hur, ?_⟩
        have h1 := hC.four_le hur
        have h2 := hC.deg5 u hur
        have hne : hdeg F u ≠ 5 := fun h =>
          hC.ind d u hdr hur h5 h ⟨hud.symm, hQ d hdQ u huQ hud.symm⟩
        omega
      rcases mate_rem_or_bad (u := u₁) hc1 hc2 with hr1 | ⟨g₁, hg₁, hdg₁, hug₁, hall₁⟩
      · exact key u₁ h1Q h1d hr1
      rcases mate_rem_or_bad (u := u₂) hc1 hc2 with hr2 | ⟨g₂, hg₂, hdg₂, hug₂, hall₂⟩
      · exact key u₂ h2Q h2d hr2
      exact (two_bad_false hC.wf hc2 (hC.deg5 d hdr) hQc hQ hdQ h1Q h2Q h1d h2d h12
        hg₁ hdg₁ hug₁ hall₁ hg₂ hdg₂ hug₂ hall₂).elim
  obtain ⟨r, hrQ, hrr, hr4⟩ := hr
  intro u hu
  by_cases hur : u = r
  · exact hur ▸ hrr
  · exact rem_of_edge hC.wf hC.ncol hrr (le_of_eq hr4) (hQ r hrQ u hu (Ne.symm hur))
      (by simp) (by simp) hur

/-- A five-clique on the four-colour side gives an all-removable five-clique of `E`. -/
theorem k5_all_removable {E : Finset (Finset V)} {X : Finset V} (hX : XSel E X)
    (hK : HasK5 (inside E (verts E \ X))) :
    ∃ Q : Finset V, Q.card = 5 ∧ OClique E Q ∧ ∀ u ∈ Q, Rem E 5 u := by
  obtain ⟨Q, hQc, hQ⟩ := hK
  exact ⟨Q, hQc, fun u hu v hv huv => (mem_inside.mp (hQ u hu v hv huv)).1,
    fun u hu => hX.remJ u (clique_all_rem hX.ctx hX.exR hQc hQ u hu)⟩

end BK9.Hyper
