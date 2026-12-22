import Hyper.MatchDefs

/-!
# A removable five-clique (v3 note A-021, set-up)

`hM : MHyp E`, and `Q` is an ordinary clique of five removable vertices.

* `clique_three_low`: at least three vertices of `Q` have degree five.
* `clique_extend`: a 5-colouring of the edges of `E₁ ⊆ E` avoiding `Q` extends over `Q` unless
  some colour is blocked at every vertex of `Q`.
* `clique_blocked`: so for `E` itself some colour is blocked at every vertex of `Q`.
* `clique_exists_col`: a 5-colouring of the edges avoiding `Q` exists.
* `clique_low_edge`, `clique_high_edges`: the edges through a vertex of `Q` other than the four
  pairs inside `Q`.

A colour `d` is *blocked at* `u ∈ Q` in `E₁` under `c` if some edge of `E₁` meets `Q` only in `u`
and all its other members have colour `d`.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

/-! ### The pairs inside `Q` and the other edges through a vertex -/

/-- The pairs `{u, u'}` with `u' ∈ Q`, `u' ≠ u`. -/
def qpairs (Q : Finset V) (u : V) : Finset (Finset V) :=
  (Q.erase u).image fun u' => ({u, u'} : Finset V)

theorem mem_qpairs {Q : Finset V} {u : V} {g : Finset V} :
    g ∈ qpairs Q u ↔ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  simp only [qpairs, mem_image, mem_erase]
  constructor
  · rintro ⟨u', ⟨h1, h2⟩, rfl⟩
    exact ⟨u', h2, h1, rfl⟩
  · rintro ⟨u', h1, h2, rfl⟩
    exact ⟨u', ⟨h2, h1⟩, rfl⟩

/-- There are `|Q| - 1` pairs at a vertex of `Q`. -/
theorem qpairs_card {Q : Finset V} {u : V} (hu : u ∈ Q) : (qpairs Q u).card + 1 = Q.card := by
  unfold qpairs
  rw [card_image_of_injOn, card_erase_of_mem hu]
  · have := card_pos.mpr ⟨u, hu⟩
    omega
  · intro a ha b hb hab
    have ha' := mem_erase.mp (mem_coe.mp ha)
    have hb' := mem_erase.mp (mem_coe.mp hb)
    have hab' : ({u, a} : Finset V) = {u, b} := hab
    have h : a ∈ ({u, b} : Finset V) := by
      rw [← hab']
      simp
    rw [mem_insert, mem_singleton] at h
    exact h.resolve_left ha'.1

/-- The edges through `u` that are not pairs inside `Q`. -/
def qrest (E : Finset (Finset V)) (Q : Finset V) (u : V) : Finset (Finset V) :=
  (E.filter fun e => u ∈ e) \ qpairs Q u

theorem mem_qrest {Q : Finset V} {u : V} {g : Finset V} :
    g ∈ qrest E Q u ↔ g ∈ E ∧ u ∈ g ∧ ∀ u' ∈ Q, u' ≠ u → g ≠ {u, u'} := by
  simp only [qrest, mem_sdiff, mem_filter, mem_qpairs]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun u' hu' hne heq => h3 ⟨u', hu', hne, heq⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun ⟨u', hu', hne, heq⟩ => h3 u' hu' hne heq⟩

/-- An edge through `u` is one of the other edges or a pair inside `Q`. -/
theorem qrest_or {Q : Finset V} {u : V} {g : Finset V} (hg : g ∈ E) (hug : u ∈ g) :
    g ∈ qrest E Q u ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  by_cases h : ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'}
  · exact Or.inr h
  · exact Or.inl (mem_qrest.mpr ⟨hg, hug, fun u' hu' hne heq => h ⟨u', hu', hne, heq⟩⟩)

/-- The other edges through a clique vertex number `hdeg E u - (|Q| - 1)`. -/
theorem qrest_card {Q : Finset V} (hQ : OClique E Q) {u : V} (hu : u ∈ Q) :
    (qrest E Q u).card + Q.card = hdeg E u + 1 := by
  have hsub : qpairs Q u ⊆ E.filter fun e => u ∈ e := by
    intro g hg
    obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp hg
    exact mem_filter.mpr ⟨hQ u hu u' hu' hne.symm, by simp⟩
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 := qpairs_card (Q := Q) hu
  unfold qrest hdeg
  omega

theorem mem_of_inter_eq {Q e : Finset V} {u : V} (h : e ∩ Q = {u}) : u ∈ e := by
  have : u ∈ e ∩ Q := by
    rw [h]
    exact mem_singleton_self u
  exact (mem_inter.mp this).1

/-- An edge meeting `Q` only in `u` is not a pair inside `Q`. -/
theorem mem_qrest_of_inter {Q e : Finset V} {u : V} (he : e ∈ E) (h : e ∩ Q = {u}) :
    e ∈ qrest E Q u := by
  refine mem_qrest.mpr ⟨he, mem_of_inter_eq h, fun u' hu' hne heq => ?_⟩
  have : u' ∈ e ∩ Q := mem_inter.mpr ⟨by rw [heq]; simp, hu'⟩
  rw [h, mem_singleton] at this
  exact hne this

/-! ### Degrees in the clique -/

theorem rem_deg (hM : MHyp E) {u : V} (hr : Rem E 5 u) : hdeg E u = 5 ∨ hdeg E u = 6 := by
  have h1 := le_hdeg_of_rem hM.wf hM.ncol hr
  have h2 := hM.deg6 u hr
  omega

/-- A clique of removable vertices has at most two vertices of degree six. -/
theorem clique_high_le (hM : MHyp E) {Q : Finset V} (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : (Q.filter fun u => hdeg E u = 6).card ≤ 2 := by
  by_contra h
  have h' : 2 < (Q.filter fun u => hdeg E u = 6).card := by omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp h'
  simp only [mem_filter] at ha hb hc
  exact hbc (hM.mat a b c (hQr a ha.1) ha.2 (hQr b hb.1) hb.2 (hQr c hc.1) hc.2
    ⟨hab, hQ a ha.1 b hb.1 hab⟩ ⟨hac, hQ a ha.1 c hc.1 hac⟩)

/-- Three vertices of the clique include one of degree five. -/
theorem clique_low_of_card (hM : MHyp E) {Q : Finset V} (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {K' : Finset V} (hK : K' ⊆ Q) (h3 : 3 ≤ K'.card) :
    ∃ u ∈ K', hdeg E u = 5 := by
  by_contra hno
  have hsub : K' ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    refine mem_filter.mpr ⟨hK hu, (rem_deg hM (hQr u (hK hu))).resolve_left fun h5 => ?_⟩
    exact hno ⟨u, hu, h5⟩
  have h1 := card_le_card hsub
  have h2 := clique_high_le hM hQ hQr
  omega

/-- `Q` has at least three vertices of degree five. -/
theorem clique_three_low (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : 3 ≤ (Q.filter fun u => hdeg E u = 5).card := by
  have h1 := clique_high_le hM hQ hQr
  have h2 : (Q.filter fun u => ¬ hdeg E u = 5) ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨huQ, (rem_deg hM (hQr u huQ)).resolve_left hu5⟩
  have h3 := card_le_card h2
  have h4 := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = 5)
  omega

/-! ### Blocked colours -/

open Classical in
/-- The colours blocked at `u` in `E₁` under `c`. -/
noncomputable def blockedAt (E₁ : Finset (Finset V)) (Q : Finset V) (c : V → ℕ) (u : V) :
    Finset ℕ :=
  (range 5).filter fun d => ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d

theorem mem_blockedAt {E₁ : Finset (Finset V)} {Q : Finset V} {c : V → ℕ} {u : V} {d : ℕ} :
    d ∈ blockedAt E₁ Q c u ↔
      d < 5 ∧ ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  simp only [blockedAt, mem_filter, mem_range]

/-- At a clique vertex at most `hdeg E u - 4` colours are blocked. -/
theorem blockedAt_card (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) (c : V → ℕ) {u : V} (hu : u ∈ Q) :
    (blockedAt E₁ Q c u).card + 4 ≤ hdeg E u := by
  have hsub : blockedAt E₁ Q c u ⊆
      ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)) := by
    intro d hd
    obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAt.mp hd
    obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) (mem_of_inter_eq heQ)
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, heQ⟩, hall _ hp1 hp2⟩
  have hsub2 : (E₁.filter fun e => e ∩ Q = {u}) ⊆ qrest E Q u := by
    intro e he
    obtain ⟨he, heQ⟩ := mem_filter.mp he
    exact mem_qrest_of_inter (h₁ he) heQ
  have h1 := card_le_card hsub
  have h2 : ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)).card
      ≤ (E₁.filter fun e => e ∩ Q = {u}).card := card_image_le
  have h3 := card_le_card hsub2
  have h4 := qrest_card hQ hu
  omega

/-! ### Extension over the clique -/

/-- **Extension over the clique.**  Let `E₁ ⊆ E` and let `c` be a 5-colouring of the edges of
`E₁` that avoid `Q`.  If no colour is blocked at every vertex of `Q`, then `E₁` is 5-colourable. -/
theorem clique_extend (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) {c : V → ℕ}
    (hc1 : ∀ v, c v < 5) (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b)
    (hno : ¬ ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d) :
    HCol E₁ 5 := by
  -- the lists: the colours not blocked
  have hLc : ∀ u ∈ Q, 9 ≤ (range 5 \ blockedAt E₁ Q c u).card + hdeg E u := by
    intro u hu
    have hsub : blockedAt E₁ Q c u ⊆ range 5 := fun d hd =>
      mem_range.mpr (mem_blockedAt.mp hd).1
    have h1 := card_sdiff_add_card_eq_card hsub
    rw [card_range] at h1
    have h2 := blockedAt_card hM hQc hQ h₁ c hu
    omega
  -- Hall's condition
  have hall : ∀ K' ⊆ Q, K'.card ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := by
    intro K' hK
    have hle := card_le_card hK
    rw [hQc] at hle
    have hone : ∀ u ∈ K', (range 5 \ blockedAt E₁ Q c u).card
        ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem (fun u => range 5 \ blockedAt E₁ Q c u) hu)
    rcases Nat.lt_or_ge K'.card 5 with h5 | h5
    · rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · simp
      · by_cases h3 : K'.card ≤ 3
        · have := hone u hu
          have := hLc u (hK hu)
          have := hM.deg6 u (hQr u (hK hu))
          omega
        · obtain ⟨w, hw, hw5⟩ := clique_low_of_card hM hQ hQr hK (by omega)
          have := hone w hw
          have := hLc w (hK hw)
          omega
    · have hKQ : K' = Q := eq_of_subset_of_card_le hK (by omega)
      rw [hKQ, hQc]
      have hsub : range 5 ⊆ Q.biUnion fun u => range 5 \ blockedAt E₁ Q c u := by
        intro d hd
        by_contra hnot
        refine hno ⟨d, mem_range.mp hd, fun u hu => ?_⟩
        by_contra hnb
        exact hnot (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hd, fun hb =>
          hnb (mem_blockedAt.mp hb).2⟩⟩)
      have := card_le_card hsub
      rw [card_range] at this
      exact this
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ u ∈ Q, γ u < 5 ∧ γ u ∉ blockedAt E₁ Q c u := by
    intro u hu
    have := hγ1 u hu
    simp only [mem_sdiff, mem_range] at this
    exact this
  refine ⟨fun v => if v ∈ Q then γ v else c v, fun v => ?_, fun e he => ?_⟩
  · by_cases hv : v ∈ Q
    · simp only [hv, ite_true]
      exact (hγ v hv).1
    · simp only [hv, ite_false]
      exact hc1 v
  · by_cases hd : Disjoint e Q
    · obtain ⟨a, ha, b, hb, hab⟩ := hc2 e he hd
      refine ⟨a, ha, b, hb, ?_⟩
      have haQ : a ∉ Q := fun h => disjoint_left.mp hd ha h
      have hbQ : b ∉ Q := fun h => disjoint_left.mp hd hb h
      simp only [haQ, hbQ, ite_false]
      exact hab
    · obtain ⟨u, hue, huQ⟩ := not_disjoint_iff.mp hd
      by_cases h2 : ∃ u' ∈ e, u' ∈ Q ∧ u' ≠ u
      · -- two clique vertices in the edge
        obtain ⟨u', hu'e, hu'Q, hne⟩ := h2
        refine ⟨u', hu'e, u, hue, ?_⟩
        simp only [hu'Q, huQ, ite_true]
        exact fun h => hne (hγ2 (mem_coe.mpr hu'Q) (mem_coe.mpr huQ) h)
      · -- the edge meets the clique only in `u`
        have h2' : ∀ x ∈ e, x ∈ Q → x = u := by
          intro x hx hxQ
          by_contra hxu
          exact h2 ⟨x, hx, hxQ, hxu⟩
        have heQ : e ∩ Q = {u} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hx, hxQ⟩
            exact h2' x hx hxQ
          · rintro rfl
            exact ⟨hue, huQ⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) hue
        have hpQ : pick u e ∉ Q := fun h => hp2 (h2' _ hp1 h)
        by_cases hall' : ∀ s ∈ e, s ≠ u → c s = c (pick u e)
        · refine ⟨u, hue, pick u e, hp1, ?_⟩
          simp only [huQ, hpQ, ite_true, ite_false]
          intro h
          exact (hγ u huQ).2 (mem_blockedAt.mpr ⟨(hγ u huQ).1, e, he, heQ, fun s hs hsu =>
            (hall' s hs hsu).trans h.symm⟩)
        · have hex : ∃ s ∈ e, s ≠ u ∧ c s ≠ c (pick u e) := by
            by_contra hnex
            refine hall' fun s hs hsu => ?_
            by_contra hcs
            exact hnex ⟨s, hs, hsu, hcs⟩
          obtain ⟨s, hs, hsu, hcs⟩ := hex
          have hsQ : s ∉ Q := fun h => hsu (h2' s hs h)
          refine ⟨s, hs, pick u e, hp1, ?_⟩
          simp only [hsQ, hpQ, ite_false]
          exact hcs

/-- In every colouring of the edges avoiding `Q`, some colour is blocked at every vertex of `Q`. -/
theorem clique_blocked (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  by_contra hno
  exact hM.ncol (clique_extend hM hQc hQ hQr (Subset.refl E) hc1 hc2 hno)

/-- A 5-colouring of the edges avoiding `Q` exists. -/
theorem clique_exists_col (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5)
    (hQr : ∀ u ∈ Q, Rem E 5 u) :
    ∃ c : V → ℕ, (∀ v, c v < 5) ∧ ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b := by
  have hne : Q.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨u, hu⟩ := hne
  obtain ⟨c, hc1, hc2⟩ := hQr u hu
  exact ⟨c, hc1, fun e he hd => hc2 e (mem_del.mpr ⟨he, fun hue => disjoint_left.mp hd hue hu⟩)⟩

/-! ### The other edges at a clique vertex -/

/-- A vertex of `Q` of degree five lies in exactly one edge that is not a pair inside `Q`; that
edge meets `Q` only there. -/
theorem clique_low_edge (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {u : V} (hu : u ∈ Q) (hlow : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  have hcard := qrest_card hQ hu
  have h1 : (qrest E Q u).card = 1 := by omega
  obtain ⟨e, he⟩ := card_eq_one.mp h1
  obtain ⟨c, hc1, hc2⟩ := clique_exists_col hM hQc hQr
  obtain ⟨d, -, hd⟩ := clique_blocked hM hQc hQ hQr hc1 hc2
  obtain ⟨e', he', heQ', -⟩ := hd u hu
  have hee : e' = e := by
    have := mem_qrest_of_inter he' heQ'
    rw [he, mem_singleton] at this
    exact this
  refine ⟨e', he', heQ', fun g hg hug => ?_⟩
  rcases qrest_or (Q := Q) hg hug with h | h
  · rw [he, mem_singleton] at h
    exact Or.inl (h.trans hee.symm)
  · exact Or.inr h

/-- A vertex of `Q` of degree six lies in exactly two edges that are not pairs inside `Q`. -/
theorem clique_high_edges (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {u : V} (hu : u ∈ Q) (hhigh : hdeg E u = 6) :
    ∃ e₁ e₂, e₁ ∈ E ∧ e₂ ∈ E ∧ e₁ ≠ e₂ ∧ u ∈ e₁ ∧ u ∈ e₂ ∧
      (∀ u' ∈ Q, u' ≠ u → e₁ ≠ {u, u'} ∧ e₂ ≠ {u, u'}) ∧
      ∀ g ∈ E, u ∈ g → g = e₁ ∨ g = e₂ ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  have hcard := qrest_card hQ hu
  have h2 : (qrest E Q u).card = 2 := by omega
  obtain ⟨e₁, e₂, hne, he⟩ := card_eq_two.mp h2
  have h1m : e₁ ∈ qrest E Q u := by
    rw [he]
    exact mem_insert_self _ _
  have h2m : e₂ ∈ qrest E Q u := by
    rw [he]
    exact mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨h1E, h1u, h1p⟩ := mem_qrest.mp h1m
  obtain ⟨h2E, h2u, h2p⟩ := mem_qrest.mp h2m
  refine ⟨e₁, e₂, h1E, h2E, hne, h1u, h2u,
    fun u' hu' hne' => ⟨h1p u' hu' hne', h2p u' hu' hne'⟩, fun g hg hug => ?_⟩
  rcases qrest_or (Q := Q) hg hug with h | h
  · rw [he, mem_insert, mem_singleton] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end BK9.Hyper
