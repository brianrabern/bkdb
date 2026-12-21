import HighSeven.Stars

/-! ## Exchange.B.Ladder -/

section
namespace V5.B.Ladder

open Finset BK9.Hyper

variable {V : Type} [DecidableEq V] {E F G : Finset (Finset V)} {N : ℕ}

def Top (N : ℕ) (E : Finset (Finset V)) (x : V) : Prop :=
  Rem E N x ∧ hdeg E x = N + 1

def Big (N : ℕ) (E : Finset (Finset V)) : Prop :=
  ∃ Q, Q.card = N + 1 ∧ OClique E Q

structure Limit (N : ℕ) (E : Finset (Finset V)) : Prop where
  size : 5 ≤ N
  wellFormed : WF E
  failure : ¬ HCol E N
  removable : ∃ v, Rem E N v
  bound : ∀ v, Rem E N v → hdeg E v ≤ N + 1

def Small (N : ℕ) (E : Finset (Finset V)) : Prop :=
  ∀ Q, OClique E Q → (∀ v ∈ Q, Top N E v) → Q.card + 3 ≤ N

structure Inputs (N : ℕ) (E : Finset (Finset V)) : Prop extends Limit N E where
  small : Small N E

structure Below (N : ℕ) (F E : Finset (Finset V)) : Prop where
  hi : ∀ x, Top N F x → Top N E x
  old : ∀ x y, Top N F x → Top N F y → (OAdj F x y ↔ OAdj E x y)

theorem Below.refl (E : Finset (Finset V)) (N : ℕ) : Below N E E :=
  ⟨fun _ h => h,fun _ _ _ _ => Iff.rfl⟩

theorem Below.trans (i : Below N G F) (j : Below N F E) : Below N G E :=
  ⟨fun _ h => j.hi _ (i.hi _ h),
   fun _ _ h t => (i.old _ _ h t).trans (j.old _ _ (i.hi _ h) (i.hi _ t))⟩

theorem Below.small (i : Below N F E) (h : Small N E) : Small N F :=
  fun Q k r => h Q (fun v hv w hw ne =>
    ((i.old v w (r _ hv) (r _ hw)).mp ⟨ne,k _ hv _ hw ne⟩).2) (fun _ m => i.hi _ (r _ m))

def Smaller (N : ℕ) (E : Finset (Finset V)) : Prop :=
  ∀ F : Finset (Finset V), (verts F).card < (verts E).card → Limit N F → Below N F E → Big N F

theorem rem_degK (hM : Inputs N E) {u : V} (hr : Rem E N u) : hdeg E u = N ∨ hdeg E u = (N+1) := by
  have h1 := le_hdeg_of_rem hM.wellFormed hM.failure hr
  have h2 := hM.bound u hr
  omega

theorem clique_high_leK (hM : Inputs N E) {Q : Finset V} (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) : (Q.filter fun u => hdeg E u = (N+1)).card + 3 ≤ N := by
  let S := Q.filter fun u => hdeg E u = N+1
  have sub : S ⊆ Q := filter_subset ..
  exact hM.small S (fun _ u _ v ne => hQ _ (sub u) _ (sub v) ne)
    (fun _ h => ⟨hQr _ (sub h),(mem_filter.mp h).2⟩)

theorem clique_low_of_cardK (hM : Inputs N E) {Q : Finset V} (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) {K' : Finset V} (hK : K' ⊆ Q) (h3 : N ≤ K'.card + 2) :
    ∃ u ∈ K', hdeg E u = N := by
  by_contra hno
  have hsub : K' ⊆ Q.filter fun u => hdeg E u = (N+1) := by
    intro u hu
    refine mem_filter.mpr ⟨hK hu, (rem_degK hM (hQr u (hK hu))).resolve_left fun h5 => ?_⟩
    exact hno ⟨u, hu, h5⟩
  have h1 := card_le_card hsub
  have h2 := clique_high_leK hM hQ hQr
  omega

theorem clique_three_lowK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) : 3 ≤ (Q.filter fun u => hdeg E u = N).card := by
  have h1 := clique_high_leK hM hQ hQr
  have h2 : (Q.filter fun u => ¬ hdeg E u = N) ⊆ Q.filter fun u => hdeg E u = (N+1) := by
    intro u hu
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨huQ, (rem_degK hM (hQr u huQ)).resolve_left hu5⟩
  have h3 := card_le_card h2
  have h4 := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = N)
  omega

open Classical in

noncomputable def blockedAtK (N : ℕ) (E₁ : Finset (Finset V)) (Q : Finset V) (c : V → ℕ) (u : V) :
    Finset ℕ :=
  (range N).filter fun d => ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d

theorem mem_blockedAtK {E₁ : Finset (Finset V)} {Q : Finset V} {c : V → ℕ} {u : V} {d : ℕ} :
    d ∈ blockedAtK N E₁ Q c u ↔
      d < N ∧ ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  simp only [blockedAtK, mem_filter, mem_range]

theorem blockedAt_cardK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) (c : V → ℕ) {u : V} (hu : u ∈ Q) :
    (blockedAtK N E₁ Q c u).card + (N-1) ≤ hdeg E u := by
  have hsub : blockedAtK N E₁ Q c u ⊆
      ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)) := by
    intro d hd
    obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAtK.mp hd
    obtain ⟨hp1, hp2⟩ := pick_spec (hM.wellFormed e (h₁ he)) (mem_of_inter_eq heQ)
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
  have hN := hM.size
  omega

theorem clique_extendK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) {c : V → ℕ}
    (hc1 : ∀ v, c v < N) (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b)
    (hno : ¬ ∃ d, d < N ∧ ∀ u ∈ Q, ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d) :
    HCol E₁ N := by

  have hN := hM.size
  have hLc : ∀ u ∈ Q, (N+N-1) ≤ (range N \ blockedAtK N E₁ Q c u).card + hdeg E u := by
    intro u hu
    have hsub : blockedAtK N E₁ Q c u ⊆ range N := fun d hd =>
      mem_range.mpr (mem_blockedAtK.mp hd).1
    have h1 := card_sdiff_add_card_eq_card hsub
    rw [card_range] at h1
    have h2 := blockedAt_cardK hM hQc hQ h₁ c hu
    omega

  have hall : ∀ K' ⊆ Q, K'.card ≤ (K'.biUnion fun u => range N \ blockedAtK N E₁ Q c u).card := by
    intro K' hK
    have hle := card_le_card hK
    rw [hQc] at hle
    have hone : ∀ u ∈ K', (range N \ blockedAtK N E₁ Q c u).card
        ≤ (K'.biUnion fun u => range N \ blockedAtK N E₁ Q c u).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem (fun u => range N \ blockedAtK N E₁ Q c u) hu)
    rcases Nat.lt_or_ge K'.card N with h5 | h5
    · rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · simp
      · by_cases h3 : K'.card + 2 ≤ N
        · have := hone u hu
          have := hLc u (hK hu)
          have := hM.bound u (hQr u (hK hu))
          omega
        · obtain ⟨w, hw, hw5⟩ := clique_low_of_cardK hM hQ hQr hK (by omega)
          have := hone w hw
          have := hLc w (hK hw)
          omega
    · have hKQ : K' = Q := eq_of_subset_of_card_le hK (by omega)
      rw [hKQ, hQc]
      have hsub : range N ⊆ Q.biUnion fun u => range N \ blockedAtK N E₁ Q c u := by
        intro d hd
        by_contra hnot
        refine hno ⟨d, mem_range.mp hd, fun u hu => ?_⟩
        by_contra hnb
        exact hnot (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hd, fun hb =>
          hnb (mem_blockedAtK.mp hb).2⟩⟩)
      have := card_le_card hsub
      rw [card_range] at this
      exact this
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ u ∈ Q, γ u < N ∧ γ u ∉ blockedAtK N E₁ Q c u := by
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
      ·
        obtain ⟨u', hu'e, hu'Q, hne⟩ := h2
        refine ⟨u', hu'e, u, hue, ?_⟩
        simp only [hu'Q, huQ, ite_true]
        exact fun h => hne (hγ2 (mem_coe.mpr hu'Q) (mem_coe.mpr huQ) h)
      ·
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
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wellFormed e (h₁ he)) hue
        have hpQ : pick u e ∉ Q := fun h => hp2 (h2' _ hp1 h)
        by_cases hall' : ∀ s ∈ e, s ≠ u → c s = c (pick u e)
        · refine ⟨u, hue, pick u e, hp1, ?_⟩
          simp only [huQ, hpQ, ite_true, ite_false]
          intro h
          exact (hγ u huQ).2 (mem_blockedAtK.mpr ⟨(hγ u huQ).1, e, he, heQ, fun s hs hsu =>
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

theorem clique_blockedK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) {c : V → ℕ} (hc1 : ∀ v, c v < N)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < N ∧ ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  by_contra hno
  exact hM.failure (clique_extendK hM hQc hQ hQr (Subset.refl E) hc1 hc2 hno)

theorem clique_exists_colK (_hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N)
    (hQr : ∀ u ∈ Q, Rem E N u) :
    ∃ c : V → ℕ, (∀ v, c v < N) ∧ ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b := by
  have hN := _hM.size
  have hne : Q.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨u, hu⟩ := hne
  obtain ⟨c, hc1, hc2⟩ := hQr u hu
  exact ⟨c, hc1, fun e he hd => hc2 e (mem_del.mpr ⟨he, fun hue => disjoint_left.mp hd hue hu⟩)⟩

theorem clique_low_edgeK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) {u : V} (hu : u ∈ Q) (hlow : hdeg E u = N) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  have hcard := qrest_card hQ hu
  have h1 : (qrest E Q u).card = 1 := by omega
  obtain ⟨e, he⟩ := card_eq_one.mp h1
  obtain ⟨c, hc1, hc2⟩ := clique_exists_colK hM hQc hQr
  obtain ⟨d, -, hd⟩ := clique_blockedK hM hQc hQ hQr hc1 hc2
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

open Classical in

noncomputable def tailsK (N : ℕ) (E : Finset (Finset V)) (Q : Finset V) : Finset V :=
  (verts E).filter fun s => ∃ u ∈ Q, hdeg E u = N ∧ ∃ e ∈ E, e ∩ Q = {u} ∧ s ∈ e ∧ s ≠ u

theorem mem_tailsK {Q : Finset V} {s : V} :
    s ∈ tailsK N E Q ↔ ∃ u ∈ Q, hdeg E u = N ∧ ∃ e ∈ E, e ∩ Q = {u} ∧ s ∈ e ∧ s ≠ u := by
  simp only [tailsK, mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨u, hu, h5, e, he, hQ, hs, hsu⟩
    exact ⟨mem_verts.mpr ⟨e, he, hs⟩, u, hu, h5, e, he, hQ, hs, hsu⟩

theorem tails_notMemK {Q : Finset V} {s : V} (hs : s ∈ tailsK N E Q) : s ∉ Q := by
  obtain ⟨u, -, -, e, -, hQ, hse, hsu⟩ := mem_tailsK.mp hs
  intro hsQ
  have : s ∈ e ∩ Q := mem_inter.mpr ⟨hse, hsQ⟩
  rw [hQ, mem_singleton] at this
  exact hsu this

theorem tails_remK (hM : Inputs N E) {Q : Finset V} (hQr : ∀ u ∈ Q, Rem E N u) {s : V}
    (hs : s ∈ tailsK N E Q) : Rem E N s := by
  obtain ⟨u, hu, h5, e, he, hQ, hse, hsu⟩ := mem_tailsK.mp hs
  exact rem_of_edge hM.wellFormed hM.failure (hQr u hu) h5.le he (mem_of_inter_eq hQ) hse hsu

theorem tails_of_lowK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) {u : V} (hu : u ∈ Q) (h5 : hdeg E u = N) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ (e.erase u).Nonempty ∧ e.erase u ⊆ tailsK N E Q ∧
      (∀ g ∈ E, g ∩ Q = {u} → g = e) ∧
      ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  obtain ⟨e, he, heQ, huniq⟩ := clique_low_edgeK hM hQc hQ hQr hu h5
  have hue := mem_of_inter_eq heQ
  refine ⟨e, he, heQ, ?_, ?_, ?_, huniq⟩
  · rw [← card_pos, card_erase_of_mem hue]
    have := hM.wellFormed e he
    omega
  · intro s hs
    exact mem_tailsK.mpr ⟨u, hu, h5, e, he, heQ, (mem_erase.mp hs).2, (mem_erase.mp hs).1⟩
  · intro g hg hgQ
    rcases huniq g hg (mem_of_inter_eq hgQ) with h | ⟨u', hu', hne, rfl⟩
    · exact h
    · exfalso
      have : u' ∈ ({u, u'} : Finset V) ∩ Q := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgQ, mem_singleton] at this
      exact hne this

theorem tails_nonemptyK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) : (tailsK N E Q).Nonempty := by
  have h3 := clique_three_lowK hM hQc hQ hQr
  obtain ⟨u, hu⟩ : (Q.filter fun u => hdeg E u = N).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨huQ, h5⟩ := mem_filter.mp hu
  obtain ⟨e, -, -, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_lowK hM hQc hQ hQr huQ h5
  exact ⟨s, hsub hs⟩

theorem tails_monoK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) {c : V → ℕ} (hc1 : ∀ v, c v < N)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < N ∧ (∀ s ∈ tailsK N E Q, c s = d) ∧
      ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  obtain ⟨d, hd, hall⟩ := clique_blockedK hM hQc hQ hQr hc1 hc2
  refine ⟨d, hd, fun s hs => ?_, hall⟩
  obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tailsK.mp hs
  obtain ⟨e', he', he'Q, hcol⟩ := hall u hu
  obtain ⟨e₀, -, -, -, -, key, -⟩ := tails_of_lowK hM hQc hQ hQr hu h5
  have h1 := key e he heQ
  have h2 := key e' he' he'Q
  rw [h1] at hse
  rw [h2] at hcol
  exact hcol s hse hsu

noncomputable def b1_JK (N : ℕ) (E : Finset (Finset V)) (Q : Finset V) : Finset (Finset V) :=
  insert (tailsK N E Q) (b1_D E Q)

theorem b1_mem_JK {Q e : Finset V} :
    e ∈ b1_JK N E Q ↔ e = tailsK N E Q ∨ (e ∈ E ∧ Disjoint e Q) := by
  simp only [b1_JK, mem_insert, b1_mem_D]

theorem b1_notMem_of_mem_JK {Q e : Finset V} (he : e ∈ b1_JK N E Q) {u : V} (hu : u ∈ Q) :
    u ∉ e := by
  rcases b1_mem_JK.mp he with rfl | ⟨-, hdis⟩
  · exact fun h => tails_notMemK h hu
  · exact fun h => disjoint_left.mp hdis h hu

theorem b1_wfK (hM : Inputs N E) {Q : Finset V} (h2 : 2 ≤ (tailsK N E Q).card) : WF (b1_JK N E Q) := by
  intro e he
  rcases b1_mem_JK.mp he with rfl | ⟨he, -⟩
  · exact h2
  · exact hM.wellFormed e he

theorem b1_ncolK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) : ¬ HCol (b1_JK N E Q) N := by
  rintro ⟨c, hc1, hc2⟩
  obtain ⟨d, -, hd, -⟩ := tails_monoK hM hQc hQ hQr hc1
    (fun e he hdis => hc2 e (b1_mem_JK.mpr (Or.inr ⟨he, hdis⟩)))
  obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (b1_mem_JK.mpr (Or.inl rfl))
  exact hab ((hd a ha).trans (hd b hb).symm)

theorem b1_rem_tailK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N)
    (hQr : ∀ u ∈ Q, Rem E N u) {s : V} (hs : s ∈ tailsK N E Q) : Rem (b1_JK N E Q) N s := by
  obtain ⟨c, hc1, hc2⟩ := clique_exists_colK hM hQc hQr
  refine ⟨c, hc1, fun e he => ?_⟩
  obtain ⟨heJ, hse⟩ := mem_del.mp he
  rcases b1_mem_JK.mp heJ with rfl | ⟨he, hdis⟩
  · exact absurd hs hse
  · exact hc2 e he hdis

theorem b1_liftK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) {w : V} (hw : Rem (b1_JK N E Q) N w) : Rem E N w := by
  obtain ⟨c, hc1, hc2⟩ := hw
  refine clique_extendK hM hQc hQ hQr (E₁ := del E w) (fun e he => (mem_del.mp he).1) hc1 ?_ ?_
  · intro e he hdis
    obtain ⟨heE, hwe⟩ := mem_del.mp he
    exact hc2 e (mem_del.mpr ⟨b1_mem_JK.mpr (Or.inr ⟨heE, hdis⟩), hwe⟩)
  · rintro ⟨d, -, hd⟩
    have key : ∀ s ∈ tailsK N E Q, c s = d ∧ s ≠ w := by
      intro s hs
      obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tailsK.mp hs
      obtain ⟨e', he', he'Q, hcol⟩ := hd u hu
      obtain ⟨he'E, hwe'⟩ := mem_del.mp he'
      obtain ⟨e₀, -, -, -, -, uniq, -⟩ := tails_of_lowK hM hQc hQ hQr hu h5
      have h1 : e = e₀ := uniq e he heQ
      have h2 : e' = e₀ := uniq e' he'E he'Q
      have hse' : s ∈ e' := by
        rw [h2, ← h1]
        exact hse
      exact ⟨hcol s hse' hsu, fun h : s = w => hwe' (h ▸ hse')⟩
    have hwS : w ∉ tailsK N E Q := fun h => (key w h).2 rfl
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (mem_del.mpr ⟨b1_mem_JK.mpr (Or.inl rfl), hwS⟩)
    exact hab ((key a ha).1.trans (key b hb).1.symm)

theorem b1_hdeg_J_leK {Q : Finset V} (v : V) :
    hdeg (b1_JK N E Q) v ≤ hdeg (b1_D E Q) v + 1 := by
  unfold hdeg b1_JK
  rw [filter_insert]
  split_ifs
  · exact card_insert_le _ _
  · omega

theorem b1_hdeg_J_notMemK {Q : Finset V} {v : V} (hv : v ∉ tailsK N E Q) :
    hdeg (b1_JK N E Q) v ≤ hdeg (b1_D E Q) v := by
  unfold hdeg b1_JK
  rw [filter_insert]
  simp only [hv, ite_false]
  exact le_rfl

theorem b1_hdeg_leK {Q : Finset V} (v : V) : hdeg (b1_JK N E Q) v ≤ hdeg E v := by
  by_cases hv : v ∈ tailsK N E Q
  · obtain ⟨u, hu, -, e, he, heQ, hve, -⟩ := mem_tailsK.mp hv
    have h1 := b1_hdeg_J_leK (N := N) (E := E) (Q := Q) v
    have h2 := b1_hdeg_D_add (E := E) (Q := Q) (v := v) (T := {e}) (by
      intro e' he'
      rw [mem_singleton] at he'
      subst he'
      exact ⟨he, hve, fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ) hu⟩)
    rw [card_singleton] at h2
    omega
  · exact (b1_hdeg_J_notMemK hv).trans (hdeg_mono b1_D_sub v)

theorem b1_hdeg_twoK {Q : Finset V} {v : V} {e₁ e₂ : Finset V} (h1 : e₁ ∈ E) (h2 : e₂ ∈ E)
    (hne : e₁ ≠ e₂) (hv1 : v ∈ e₁) (hv2 : v ∈ e₂) (hd1 : ¬ Disjoint e₁ Q)
    (hd2 : ¬ Disjoint e₂ Q) : hdeg (b1_JK N E Q) v + 1 ≤ hdeg E v := by
  have h1' := b1_hdeg_J_leK (N := N) (E := E) (Q := Q) v
  have h2' := b1_hdeg_D_add (E := E) (Q := Q) (v := v) (T := {e₁, e₂}) (by
    intro e he
    rw [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨h1, hv1, hd1⟩
    · exact ⟨h2, hv2, hd2⟩)
  rw [card_pair hne] at h2'
  omega

theorem b1_pair_falseK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) {p q : V} (hS : tailsK N E Q = {p, q})
    (hp : hdeg (b1_JK N E Q) p = (N+1)) (hq : hdeg (b1_JK N E Q) q = (N+1)) : False := by
  have h3 := clique_three_lowK hM hQc hQ hQr
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    two_lt_card_iff.mp (by omega : 2 < (Q.filter fun u => hdeg E u = N).card)
  simp only [mem_filter] at ha hb hc
  have hedge : ∀ u ∈ Q, hdeg E u = N →
      (∃ e ∈ E, e ∩ Q = {u} ∧ p ∈ e) ∨ (∃ e ∈ E, e ∩ Q = {u} ∧ q ∈ e) := by
    intro u hu h5
    obtain ⟨e, he, heQ, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_lowK hM hQc hQ hQr hu h5
    have hsS := hsub hs
    rw [hS, mem_insert, mem_singleton] at hsS
    have hse := (mem_erase.mp hs).2
    rcases hsS with h | h
    · exact Or.inl ⟨e, he, heQ, h ▸ hse⟩
    · exact Or.inr ⟨e, he, heQ, h ▸ hse⟩
  have hshare : ∀ x ∈ tailsK N E Q, hdeg (b1_JK N E Q) x = (N+1) → ∀ u ∈ Q, ∀ u' ∈ Q, u ≠ u' →
      (∃ e ∈ E, e ∩ Q = {u} ∧ x ∈ e) → (∃ e ∈ E, e ∩ Q = {u'} ∧ x ∈ e) → False := by
    rintro x hx hx6 u hu u' hu' hne ⟨e, he, heQ, hxe⟩ ⟨e', he', heQ', hxe'⟩
    have hee : e ≠ e' := by
      rintro rfl
      rw [heQ] at heQ'
      exact hne (singleton_injective heQ')
    have h1 := b1_hdeg_twoK (N := N) (Q := Q) he he' hee hxe hxe'
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ) hu)
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ') hu')
    have h2 := hM.bound x (tails_remK hM hQr hx)
    omega
  have hpS : p ∈ tailsK N E Q := by
    rw [hS]
    simp
  have hqS : q ∈ tailsK N E Q := by
    rw [hS]
    simp
  have Pp := hshare p hpS hp
  have Pq := hshare q hqS hq
  rcases hedge a ha.1 ha.2 with h1 | h1 <;> rcases hedge b hb.1 hb.2 with h2 | h2 <;>
    rcases hedge c hc.1 hc.2 with h3 | h3
  all_goals first
    | exact Pp a ha.1 b hb.1 hab h1 h2
    | exact Pp a ha.1 c hc.1 hac h1 h3
    | exact Pp b hb.1 c hc.1 hbc h2 h3
    | exact Pq a ha.1 b hb.1 hab h1 h2
    | exact Pq a ha.1 c hc.1 hac h1 h3
    | exact Pq b hb.1 c hc.1 hbc h2 h3

theorem b1_mhypK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) (h2 : 2 ≤ (tailsK N E Q).card) :
    Limit N (b1_JK N E Q) ∧ Below N (b1_JK N E Q) E := by
  have lift6 : ∀ v, Rem (b1_JK N E Q) N v → hdeg (b1_JK N E Q) v = (N+1) →
      Rem E N v ∧ hdeg E v = (N+1) := by
    intro v hr h6
    have hr' := b1_liftK hM hQc hQ hQr hr
    have h1 := hM.bound v hr'
    have h2 := b1_hdeg_leK (N := N) (E := E) (Q := Q) v
    exact ⟨hr', by omega⟩
  refine ⟨⟨hM.size,b1_wfK hM h2, b1_ncolK hM hQc hQ hQr, ?_, ?_⟩, ?_⟩
  · obtain ⟨s, hs⟩ := tails_nonemptyK hM hQc hQ hQr
    exact ⟨s, b1_rem_tailK hM hQc hQr hs⟩
  · intro v hr
    exact (b1_hdeg_leK v).trans (hM.bound v (b1_liftK hM hQc hQ hQr hr))
  · refine ⟨fun _ h => lift6 _ h.1 h.2,?_⟩
    have out {x} (h : Top N (b1_JK N E Q) x) : x ∉ Q := by
      have hn := hM.size
      obtain ⟨e,he,hxe⟩ := mem_verts.mp (hdeg_pos_iff.mp (show 0 < hdeg (b1_JK N E Q) x by rw [h.2]; omega))
      exact fun hx => b1_notMem_of_mem_JK he hx hxe
    intro x y hx hy
    constructor
    · intro ad
      rcases b1_mem_JK.mp ad.2 with h|h
      · exact (b1_pair_falseK hM hQc hQ hQr h.symm hx.2 hy.2).elim
      exact ⟨ad.1,h.1⟩
    · intro ad
      refine ⟨ad.1,b1_mem_JK.mpr (Or.inr ⟨ad.2,?_⟩)⟩
      simp [disjoint_left,out hx,out hy]

theorem b1_verts_ltK (size : 5 ≤ N) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q) :
    (verts (b1_JK N E Q)).card < (verts E).card := by
  obtain ⟨u, hu⟩ : Q.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨u', hu', hne⟩ := exists_mem_ne (by omega : 1 < Q.card) u
  refine card_lt_card ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, hxe⟩ := mem_verts.mp hx
    rcases b1_mem_JK.mp he with rfl | ⟨he, -⟩
    · obtain ⟨-, -, -, e, he, -, hxe', -⟩ := mem_tailsK.mp hxe
      exact mem_verts.mpr ⟨e, he, hxe'⟩
    · exact mem_verts.mpr ⟨e, he, hxe⟩
  · intro hsub
    have hmem : u ∈ verts (b1_JK N E Q) :=
      hsub (mem_verts.mpr ⟨{u, u'}, hQ u hu u' hu' hne.symm, by simp⟩)
    obtain ⟨e, he, hue⟩ := mem_verts.mp hmem
    exact b1_notMem_of_mem_JK he hu hue

theorem b1_matesK {G : Finset (Finset V)} (hwf : WF G) {K : Finset V} (hKc : K.card = (N+1))
    (hK : OClique G K) {w : V} (hw : w ∈ K) (hr : Rem G N w) (hd : hdeg G w ≤ (N+1)) {m₁ m₂ : V}
    (h1 : m₁ ∈ K) (h2 : m₂ ∈ K) (h1w : m₁ ≠ w) (h2w : m₂ ≠ w) (h12 : m₁ ≠ m₂) :
    Rem G N m₁ ∨ Rem G N m₂ := by
  obtain ⟨c, hc1, hc2⟩ := hr

  have hdiff : ∀ x ∈ K, ∀ y ∈ K, x ≠ w → y ≠ w → x ≠ y → c x ≠ c y := by
    intro x hx y hy hxw hyw hxy
    have hmem : ({x, y} : Finset V) ∈ del G w := by
      refine mem_del.mpr ⟨hK x hx y hy hxy, ?_⟩
      rw [mem_insert, mem_singleton]
      rintro (h | h)
      · exact hxw h.symm
      · exact hyw h.symm
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ hmem
    rw [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hab
    · exact hab.symm
    · exact absurd rfl hab

  have hgood : ∀ m, (¬ ∃ g ∈ G, w ∈ g ∧ m ∉ g ∧ ∀ s ∈ g, s ≠ w → c s = c m) → Rem G N m := by
    intro m hno
    refine ⟨Function.update c w (c m), fun x => ?_, fun g hg => ?_⟩
    · by_cases h : x = w
      · subst h
        rw [Function.update_self]
        exact hc1 m
      · rw [Function.update_of_ne h]
        exact hc1 x
    · obtain ⟨hgG, hmg⟩ := mem_del.mp hg
      by_cases hwg : w ∈ g
      · by_contra hcon
        refine hno ⟨g, hgG, hwg, hmg, fun s hs hsw => ?_⟩
        by_contra hne
        refine hcon ⟨s, hs, w, hwg, ?_⟩
        rw [Function.update_of_ne hsw, Function.update_self]
        exact hne
      · obtain ⟨x, hx, y, hy, hxy⟩ := hc2 g (mem_del.mpr ⟨hgG, hwg⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        rw [Function.update_of_ne (fun h : x = w => hwg (h ▸ hx)),
          Function.update_of_ne (fun h : y = w => hwg (h ▸ hy))]
        exact hxy
  by_contra hcon
  have hn1 : ¬ Rem G N m₁ := fun h => hcon (Or.inl h)
  have hn2 : ¬ Rem G N m₂ := fun h => hcon (Or.inr h)
  have hb1 : ∃ g ∈ G, w ∈ g ∧ m₁ ∉ g ∧ ∀ s ∈ g, s ≠ w → c s = c m₁ := by
    by_contra h
    exact hn1 (hgood m₁ h)
  have hb2 : ∃ g ∈ G, w ∈ g ∧ m₂ ∉ g ∧ ∀ s ∈ g, s ≠ w → c s = c m₂ := by
    by_contra h
    exact hn2 (hgood m₂ h)
  obtain ⟨g₁, hg₁, hwg₁, hm₁, hall₁⟩ := hb1
  obtain ⟨g₂, hg₂, hwg₂, hm₂, hall₂⟩ := hb2

  have hq : ∀ m ∈ K, m ≠ w → ∀ g ∈ G, w ∈ g → m ∉ g → (∀ s ∈ g, s ≠ w → c s = c m) →
      g ∈ qrest G K w := by
    intro m hm hmw g hg hwg hmg hall
    refine mem_qrest.mpr ⟨hg, hwg, fun u' hu' hne heq => ?_⟩
    have hu'g : u' ∈ g := by
      rw [heq]
      simp
    have hu'm : u' ≠ m := by
      rintro rfl
      exact hmg hu'g
    exact hdiff u' hu' m hm hne hmw hu'm (hall u' hu'g hne)
  have hcard := qrest_card hK hw
  have hle : (qrest G K w).card ≤ 1 := by omega
  have heq : g₁ = g₂ := card_le_one.mp hle g₁ (hq m₁ h1 h1w g₁ hg₁ hwg₁ hm₁ hall₁) g₂
    (hq m₂ h2 h2w g₂ hg₂ hwg₂ hm₂ hall₂)
  obtain ⟨hp1, hp2⟩ := pick_spec (hwf g₁ hg₁) hwg₁
  have e1 := hall₁ _ hp1 hp2
  have e2 := hall₂ (pick w g₁) (heq ▸ hp1) hp2
  exact hdiff m₁ h1 m₂ h2 h1w h2w h12 (e1.symm.trans e2)

theorem all_rem {G : Finset (Finset V)} (hMG : Limit N G)
    (thin : ∀ Q, OClique G Q → (∀ v ∈ Q, Top N G v) → Q.card < N) {K : Finset V} (hKc : K.card = (N+1))
    (hK : OClique G K) {w : V} (hw : w ∈ K) (hr : Rem G N w) : ∀ x ∈ K, Rem G N x := by
  classical
  have hNc : (K.filter fun x => ¬ Rem G N x).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter] at ha hb
    by_contra hab
    have haw : a ≠ w := by
      rintro rfl
      exact ha.2 hr
    have hbw : b ≠ w := by
      rintro rfl
      exact hb.2 hr
    rcases b1_matesK hMG.wellFormed hKc hK hw hr (hMG.bound w hr) ha.1 hb.1 haw hbw hab with h | h
    · exact ha.2 h
    · exact hb.2 h
  have hsum := card_filter_add_card_filter_not (s := K) (fun x => Rem G N x)
  have hRK : (K.filter fun x => Rem G N x) ⊆ K := filter_subset _ _
  have hRcl : OClique G (K.filter fun x => Rem G N x) := fun u hu v hv huv =>
    hK u (hRK hu) v (hRK hv) huv
  have hRr : ∀ u ∈ K.filter fun x => Rem G N x, Rem G N u := fun u hu => (mem_filter.mp hu).2
  obtain ⟨r, hrR, hr5⟩ : ∃ r ∈ K.filter (fun x => Rem G N x), hdeg G r ≤ N := by
    by_contra! no
    have := thin _ hRcl fun v hv => ⟨hRr v hv,le_antisymm (hMG.bound _ (hRr v hv)) (no v hv)⟩
    omega
  intro x hx
  by_cases hxr : x = r
  · subst hxr
    exact hRr x hrR
  · exact rem_of_edge hMG.wellFormed hMG.failure (hRr r hrR) hr5 (hK r (hRK hrR) x hx (Ne.symm hxr))
      (by simp) (by simp) hxr

theorem b1_all_remK {G : Finset (Finset V)} (hMG : Inputs N G) {K : Finset V} (hKc : K.card = N+1)
    (hK : OClique G K) {w : V} (hw : w ∈ K) (hr : Rem G N w) : ∀ x ∈ K, Rem G N x :=
  all_rem hMG.toLimit (fun _ c r => by have := hMG.small _ c r; omega) hKc hK hw hr

theorem b1_colourK (hM : Inputs N E) {K : Finset V} (hKc : K.card = (N+1)) {w z : V} (hw : w ∈ K)
    (hz : z ∈ K) (hwz : w ≠ z) (hnE : ({w, z} : Finset V) ∉ E)
    (hpair : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} → ({u, v} : Finset V) ∈ E)
    (hKr : ∀ x ∈ K, Rem E N x) : HCol E N := by
  classical
  have hpair' : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ¬ (u = w ∧ v = z) → ¬ (u = z ∧ v = w) →
      ({u, v} : Finset V) ∈ E := by
    intro u hu v hv huv h1 h2
    refine hpair u hu v hv huv fun heq => ?_
    have hu' : u ∈ ({w, z} : Finset V) := by
      rw [← heq]
      simp
    have hv' : v ∈ ({w, z} : Finset V) := by
      rw [← heq]
      simp
    rw [mem_insert, mem_singleton] at hu' hv'
    rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
    · exact huv (hu'.trans hv'.symm)
    · exact h1 ⟨hu', hv'⟩
    · exact h2 ⟨hu', hv'⟩
    · exact huv (hu'.trans hv'.symm)

  obtain ⟨F, hFdef⟩ : ∃ F : Finset V, F = (K.erase w).erase z := ⟨_, rfl⟩
  have hFmem : ∀ x, x ∈ F ↔ x ∈ K ∧ x ≠ w ∧ x ≠ z := by
    intro x
    rw [hFdef, mem_erase, mem_erase]
    tauto
  have hFc : F.card = (N-1) := by
    rw [hFdef, card_erase_of_mem (mem_erase.mpr ⟨hwz.symm, hz⟩), card_erase_of_mem hw, hKc, Nat.add_sub_cancel]
  have hKcase : ∀ x ∈ K, x = w ∨ x = z ∨ x ∈ F := by
    intro x hx
    by_cases h1 : x = w
    · exact Or.inl h1
    · by_cases h2 : x = z
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ((hFmem x).mpr ⟨hx, h1, h2⟩))

  have hKz : OClique E (K.erase z) := by
    intro u hu v hv huv
    obtain ⟨huz, huK⟩ := mem_erase.mp hu
    obtain ⟨hvz, hvK⟩ := mem_erase.mp hv
    exact hpair' u huK v hvK huv (fun h => hvz h.2) (fun h => huz h.1)
  have hKw : OClique E (K.erase w) := by
    intro u hu v hv huv
    obtain ⟨huw, huK⟩ := mem_erase.mp hu
    obtain ⟨hvw, hvK⟩ := mem_erase.mp hv
    exact hpair' u huK v hvK huv (fun h => huw h.1) (fun h => hvw h.2)
  have hKzc : (K.erase z).card = N := by rw [card_erase_of_mem hz, hKc, Nat.add_sub_cancel]
  have hKwc : (K.erase w).card = N := by rw [card_erase_of_mem hw, hKc, Nat.add_sub_cancel]
  have hFcl : OClique E F := by
    intro u hu v hv huv
    obtain ⟨huK, huw, -⟩ := (hFmem u).mp hu
    obtain ⟨hvK, hvw, -⟩ := (hFmem v).mp hv
    exact hKw u (mem_erase.mpr ⟨huw, huK⟩) v (mem_erase.mpr ⟨hvw, hvK⟩) huv
  have hFr : ∀ f₀ ∈ F, Rem E N f₀ := fun f₀ hf => hKr f₀ ((hFmem f₀).mp hf).1
  have hdw := hM.bound w (hKr w hw)
  have hdz := hM.bound z (hKr z hz)

  obtain ⟨X, hXdef⟩ : ∃ X : Finset (Finset V),
      X = E.filter (fun g => (w ∈ g ∨ z ∈ g) ∧ ∀ x ∈ g, x ∈ K → x = w ∨ x = z) := ⟨_, rfl⟩
  have hXmem : ∀ g, g ∈ X ↔ g ∈ E ∧ (w ∈ g ∨ z ∈ g) ∧ ∀ x ∈ g, x ∈ K → x = w ∨ x = z := by
    intro g
    rw [hXdef, mem_filter]
  have hXc : X.card ≤ 4 := by
    have hsub : X ⊆ qrest E (K.erase z) w ∪ qrest E (K.erase w) z := by
      intro g hg
      obtain ⟨hgE, hwz', hall⟩ := (hXmem g).mp hg
      rcases hwz' with h | h
      · refine mem_union_left _ (mem_qrest.mpr ⟨hgE, h, fun u' hu' hne heq => ?_⟩)
        obtain ⟨hu'z, hu'K⟩ := mem_erase.mp hu'
        have hu'g : u' ∈ g := by
          rw [heq]
          simp
        rcases hall u' hu'g hu'K with h' | h'
        · exact hne h'
        · exact hu'z h'
      · refine mem_union_right _ (mem_qrest.mpr ⟨hgE, h, fun u' hu' hne heq => ?_⟩)
        obtain ⟨hu'w, hu'K⟩ := mem_erase.mp hu'
        have hu'g : u' ∈ g := by
          rw [heq]
          simp
        rcases hall u' hu'g hu'K with h' | h'
        · exact hu'w h'
        · exact hne h'
    have h1 := qrest_card hKz (mem_erase.mpr ⟨hwz, hw⟩)
    have h2 := qrest_card hKw (mem_erase.mpr ⟨hwz.symm, hz⟩)
    have h3 := (card_le_card hsub).trans (card_union_le _ _)
    omega

  have ht : ∀ g ∈ X, ∃ t, t ∈ g ∧ t ≠ w ∧ t ≠ z := by
    intro g hg
    obtain ⟨hgE, -, -⟩ := (hXmem g).mp hg
    by_contra hno
    have hsub : g ⊆ {w, z} := by
      intro t ht
      rw [mem_insert, mem_singleton]
      by_cases h : t = w
      · exact Or.inl h
      · by_cases h' : t = z
        · exact Or.inr h'
        · exact absurd ⟨t, ht, h, h'⟩ hno
    have hcard := hM.wellFormed g hgE
    have hgeq : g = {w, z} := eq_of_subset_of_card_le hsub (by
      rw [card_pair hwz]
      exact hcard)
    exact hnE (hgeq ▸ hgE)
  have : Nonempty V := ⟨w⟩
  choose! t ht1 ht2 ht3 using ht
  obtain ⟨c₀, hc1, hc2⟩ := hKr w hw

  have hN := hM.size
  obtain ⟨α, hα, hαn⟩ : ∃ α ∈ range N, α ∉ X.image (fun g => c₀ (t g)) := by
    apply exists_mem_notMem_of_card_lt_card
    rw [card_range]
    exact lt_of_le_of_lt card_image_le (by omega)
  rw [mem_range] at hα

  obtain ⟨L, hLdef⟩ : ∃ L : V → Finset ℕ, ∀ f₀, L f₀ = ((range N).erase α) \
      ((E.filter fun g => g ∩ K = {f₀}).image fun g => c₀ (pick f₀ g)) := ⟨_, fun _ => rfl⟩
  have hLc : ∀ f₀ ∈ F, (N+N-1) ≤ (L f₀).card + hdeg E f₀ := by
    intro f₀ hf
    obtain ⟨hf₀, hfw, hfz⟩ := (hFmem f₀).mp hf
    have hsub : qpairs K f₀ ∪ (E.filter fun g => g ∩ K = {f₀}) ⊆ E.filter fun e => f₀ ∈ e := by
      intro g hg
      rcases mem_union.mp hg with h | h
      · obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp h
        exact mem_filter.mpr ⟨hpair' f₀ hf₀ u' hu' hne.symm (fun h => hfw h.1)
          (fun h => hfz h.1), by simp⟩
      · obtain ⟨hgE, hgK⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hgE, mem_of_inter_eq hgK⟩
    have hdisj : Disjoint (qpairs K f₀) (E.filter fun g => g ∩ K = {f₀}) := by
      rw [disjoint_left]
      intro g hg hg'
      obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp hg
      have hgK := (mem_filter.mp hg').2
      have hmem : u' ∈ ({f₀, u'} : Finset V) ∩ K := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgK, mem_singleton] at hmem
      exact hne hmem
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at h1
    have h2 := qpairs_card (Q := K) hf₀
    have h3 : ((E.filter fun g => g ∩ K = {f₀}).image fun g => c₀ (pick f₀ g)).card
        ≤ (E.filter fun g => g ∩ K = {f₀}).card := card_image_le
    have h4 := le_card_sdiff ((E.filter fun g => g ∩ K = {f₀}).image fun g => c₀ (pick f₀ g))
      ((range N).erase α)
    rw [card_erase_of_mem (mem_range.mpr hα), card_range] at h4
    have h5 : hdeg E f₀ = (E.filter fun e => f₀ ∈ e).card := rfl
    rw [hLdef f₀]
    omega

  have hall : ∀ K' ⊆ F, K'.card ≤ (K'.biUnion L).card := by
    intro K' hK'
    have hle := card_le_card hK'
    rw [hFc] at hle
    have hone : ∀ u ∈ K', (L u).card ≤ (K'.biUnion L).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem L hu)
    rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    · by_cases h3 : K'.card + 2 ≤ N
      · have := hone u hu
        have := hLc u (hK' hu)
        have := hM.bound u (hFr u (hK' hu))
        omega
      · obtain ⟨x, hx, hx5⟩ := clique_low_of_cardK hM hFcl hFr hK' (by omega)
        have := hone x hx
        have := hLc x (hK' hx)
        omega
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ f₀ ∈ F, γ f₀ < N ∧ γ f₀ ≠ α ∧ ∀ g ∈ E, g ∩ K = {f₀} → c₀ (pick f₀ g) ≠ γ f₀ := by
    intro f₀ hf
    have hmem := hγ1 f₀ hf
    rw [hLdef f₀, mem_sdiff, mem_erase, mem_range] at hmem
    exact ⟨hmem.1.2, hmem.1.1, fun g hg hgK heq =>
      hmem.2 (mem_image.mpr ⟨g, mem_filter.mpr ⟨hg, hgK⟩, heq⟩)⟩

  obtain ⟨col, hcol⟩ : ∃ col : V → ℕ, ∀ v, col v =
      if v = w ∨ v = z then α else if v ∈ F then γ v else c₀ v := ⟨_, fun _ => rfl⟩
  have hcw : col w = α := by
    rw [hcol]
    simp
  have hcz : col z = α := by
    rw [hcol]
    simp
  have hcF : ∀ f₀ ∈ F, col f₀ = γ f₀ := by
    intro f₀ hf
    obtain ⟨-, hfw, hfz⟩ := (hFmem f₀).mp hf
    rw [hcol]
    simp only [hfw, hfz, or_self, hf, ite_false, ite_true]
  have hcO : ∀ x, x ∉ K → col x = c₀ x := by
    intro x hx
    have hxw : x ≠ w := by
      rintro rfl
      exact hx hw
    have hxz : x ≠ z := by
      rintro rfl
      exact hx hz
    have hxF : x ∉ F := fun h => hx ((hFmem x).mp h).1
    rw [hcol]
    simp only [hxw, hxz, or_self, hxF, ite_false]
  refine ⟨col, fun v => ?_, fun g hg => ?_⟩
  · rw [hcol]
    split_ifs with h1 h2
    · exact hα
    · exact (hγ v h2).1
    · exact hc1 v
  · by_cases hf : ∃ f₀ ∈ g, f₀ ∈ F
    · obtain ⟨f₀, hfg, hfF⟩ := hf
      obtain ⟨hf₀, hfw, hfz⟩ := (hFmem f₀).mp hfF
      by_cases hx : ∃ x ∈ g, x ∈ K ∧ x ≠ f₀
      · obtain ⟨x, hxg, hxK, hxf⟩ := hx
        refine ⟨x, hxg, f₀, hfg, ?_⟩
        rw [hcF f₀ hfF]
        rcases hKcase x hxK with h | h | hxF
        · rw [h, hcw]
          exact (hγ f₀ hfF).2.1.symm
        · rw [h, hcz]
          exact (hγ f₀ hfF).2.1.symm
        · rw [hcF x hxF]
          exact fun h => hxf (hγ2 (mem_coe.mpr hxF) (mem_coe.mpr hfF) h)
      · have hgK : g ∩ K = {f₀} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hxg, hxK⟩
            by_contra hxf
            exact hx ⟨x, hxg, hxK, hxf⟩
          · rintro rfl
            exact ⟨hfg, hf₀⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wellFormed g hg) hfg
        have hpK : pick f₀ g ∉ K := fun h => hx ⟨_, hp1, h, hp2⟩
        refine ⟨pick f₀ g, hp1, f₀, hfg, ?_⟩
        rw [hcO _ hpK, hcF f₀ hfF]
        exact (hγ f₀ hfF).2.2 g hg hgK
    · have hnoF : ∀ x ∈ g, x ∈ K → x = w ∨ x = z := by
        intro x hxg hxK
        rcases hKcase x hxK with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd ⟨x, hxg, h⟩ hf
      by_cases hwzg : w ∈ g ∨ z ∈ g
      · have hgX : g ∈ X := (hXmem g).mpr ⟨hg, hwzg, hnoF⟩
        have htK : t g ∉ K := fun h =>
          (hnoF _ (ht1 g hgX) h).elim (ht2 g hgX) (ht3 g hgX)
        have hne : c₀ (t g) ≠ α := fun h => hαn (mem_image.mpr ⟨g, hgX, h⟩)
        rcases hwzg with h | h
        · refine ⟨t g, ht1 g hgX, w, h, ?_⟩
          rw [hcO _ htK, hcw]
          exact hne
        · refine ⟨t g, ht1 g hgX, z, h, ?_⟩
          rw [hcO _ htK, hcz]
          exact hne
      · have hwg : w ∉ g := fun h => hwzg (Or.inl h)
        have hzg : z ∉ g := fun h => hwzg (Or.inr h)
        obtain ⟨a, ha, b, hb, hab⟩ := hc2 g (mem_del.mpr ⟨hg, hwg⟩)
        have hout : ∀ x ∈ g, x ∉ K := fun x hxg hxK =>
          (hnoF x hxg hxK).elim (fun h : x = w => hwg (h ▸ hxg)) (fun h : x = z => hzg (h ▸ hxg))
        refine ⟨a, ha, b, hb, ?_⟩
        rw [hcO a (hout a ha), hcO b (hout b hb)]
        exact hab

theorem tails_card_le_oneK (hM : Inputs N E) (notBig : ¬ Big N E) (IH : Smaller N E) {Q : Finset V}
    (hQc : Q.card = N) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E N u) :
    (tailsK N E Q).card ≤ 1 := by
  by_contra hcon
  have h2 : 2 ≤ (tailsK N E Q).card := by omega
  obtain ⟨lim,below⟩ := b1_mhypK hM hQc hQ hQr h2
  obtain ⟨K, hKc, hK⟩ := IH (b1_JK N E Q) (b1_verts_ltK hM.size hQc hQ) lim below
  have hMJ : Inputs N (b1_JK N E Q) := ⟨lim,below.small hM.small⟩
  by_cases h : ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧ ({u, v} : Finset V) = tailsK N E Q
  · obtain ⟨w, hw, z, hz, hwz, hS⟩ := h
    have hother : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} →
        ({u, v} : Finset V) ∈ E := by
      intro u hu v hv huv hne
      rcases b1_mem_JK.mp (hK u hu v hv huv) with h | h
      · exact absurd (h.trans hS.symm) hne
      · exact h.1
    have hnE : ({w, z} : Finset V) ∉ E := by
      intro hE
      refine notBig ⟨K, hKc, fun u hu v hv huv => ?_⟩
      by_cases hne : ({u, v} : Finset V) = {w, z}
      · rw [hne]
        exact hE
      · exact hother u hu v hv huv hne
    have hwS : w ∈ tailsK N E Q := by
      rw [← hS]
      simp
    have hKrJ := b1_all_remK hMJ hKc hK hw (b1_rem_tailK hM hQc hQr hwS)
    have hKr : ∀ x ∈ K, Rem E N x := fun x hx => b1_liftK hM hQc hQ hQr (hKrJ x hx)
    exact hM.failure (b1_colourK hM hKc hw hz hwz hnE hother hKr)
  · refine notBig ⟨K, hKc, fun u hu v hv huv => ?_⟩
    rcases b1_mem_JK.mp (hK u hu v hv huv) with h' | h'
    · exact absurd ⟨u, hu, v, hv, huv, h'⟩ h
    · exact h'.1

theorem b2_lowK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) {w : V} (hS : tailsK N E Q = {w}) {u : V} (hu : u ∈ Q)
    (h5 : hdeg E u = N) :
    ({u, w} : Finset V) ∈ E ∧ ∀ g ∈ E, g ∩ Q = {u} → g = {u, w} := by
  obtain ⟨e, he, heQ, hne, hsub, huniq, -⟩ := tails_of_lowK hM hQc hQ hQr hu h5
  rw [hS] at hsub
  have h1 : e.erase u = {w} := (Finset.Nonempty.subset_singleton_iff hne).mp hsub
  have h2 : insert u (e.erase u) = e := insert_erase (mem_of_inter_eq heQ)
  rw [h1] at h2
  refine ⟨?_, fun g hg hgQ => (huniq g hg hgQ).trans h2.symm⟩
  rw [h2]
  exact he

theorem b2_inter_cardK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) {a : V} (ha : a ∈ Q) :
    (E.filter fun e => e ∩ Q = {a}).card ≤ 2 := by
  have hsub : (E.filter fun e => e ∩ Q = {a}) ⊆ qrest E Q a := by
    intro e he
    exact mem_qrest_of_inter (mem_filter.mp he).1 (mem_filter.mp he).2
  have h1 := card_le_card hsub
  have h2 := qrest_card hQ ha
  have h3 := hM.bound a (hQr a ha)
  omega

theorem b2_optsK (hM : Inputs N E) {Q : Finset V} (hQc : Q.card = N) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E N u) {w : V} (hS : tailsK N E Q = {w}) {a : V} (ha : a ∈ Q)
    (haw : ({a, w} : Finset V) ∉ E) :
    N ≤ ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card +
      (E.filter fun e => e ∩ Q = {a}).card := by
  obtain ⟨c₀, h01, h02⟩ := clique_exists_colK hM hQc hQr
  have hwT : w ∈ tailsK N E Q := by
    rw [hS]
    exact mem_singleton_self w
  have hwQ : w ∉ Q := tails_notMemK hwT
  have haw' : a ≠ w := fun h => hwQ (h ▸ ha)
  have hsub : range N ⊆
      (((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image fun g => c₀ (pick w g)) ∪
        ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g)) := by
    intro α hα
    rw [mem_union]
    by_contra hno
    obtain ⟨hbad, hserve⟩ := not_or.mp hno
    have hαN : α < N := mem_range.mp hα
    have hc1 : ∀ v, Function.update c₀ w α v < N := by
      intro x
      by_cases h : x = w
      · subst h
        rw [Function.update_self]
        exact hαN
      · rw [Function.update_of_ne h]
        exact h01 x
    have hc2 : ∀ e ∈ E, Disjoint e Q →
        ∃ x ∈ e, ∃ y ∈ e, Function.update c₀ w α x ≠ Function.update c₀ w α y := by
      intro e he hd
      by_cases hwe : w ∈ e
      · obtain ⟨h1, h2⟩ := pick_spec (hM.wellFormed e he) hwe
        refine ⟨pick w e, h1, w, hwe, ?_⟩
        rw [Function.update_of_ne h2, Function.update_self]
        exact fun h => hbad (mem_image.mpr
          ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨he, hwe⟩, hd⟩, h⟩)
      · obtain ⟨x, hx, y, hy, hxy⟩ := h02 e he hd
        refine ⟨x, hx, y, hy, ?_⟩
        rw [Function.update_of_ne (fun h : x = w => hwe (h ▸ hx)),
          Function.update_of_ne (fun h : y = w => hwe (h ▸ hy))]
        exact hxy
    obtain ⟨d, -, hd1, hd2⟩ := tails_monoK hM hQc hQ hQr hc1 hc2
    have hdα : α = d := by
      rw [← hd1 w hwT, Function.update_self]
    obtain ⟨g, hg, hgQ, hall⟩ := hd2 a ha
    obtain ⟨h1, h2, h3⟩ := b2_pick2_spec hM.wellFormed hg (mem_of_inter_eq hgQ) haw'
      (fun h => haw (h ▸ hg))
    have hcol := hall (b2_pick2 a w g) h1 h2
    rw [Function.update_of_ne h3, ← hdα] at hcol
    exact hserve (mem_image.mpr ⟨g, mem_filter.mpr ⟨hg, hgQ⟩, hcol⟩)
  have h1 := card_le_card hsub
  rw [card_range] at h1
  have h2 := card_union_le
    (((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image fun g => c₀ (pick w g))
    ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g))
  have h3 : (((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image
      fun g => c₀ (pick w g)).card ≤
      ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card := card_image_le
  have h4 : ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g)).card ≤
      (E.filter fun e => e ∩ Q = {a}).card := card_image_le
  omega

structure b2_CfgK (N : ℕ) (E : Finset (Finset V)) (Q : Finset V) (w a : V) : Prop where
  hM : Inputs N E
  hQc : Q.card = N
  hQ : OClique E Q
  hQr : ∀ u ∈ Q, Rem E N u
  hwQ : w ∉ Q
  haQ : a ∈ Q
  low : ∃ u ∈ Q, ∀ g ∈ E, g ∩ Q = {u} → g = {u, w}
  high : ∀ g ∈ E, g ∩ Q = {a} → w ∉ g
  Dw : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card = N - 2

theorem b2_partAK (hM : Inputs N E) (notBig : ¬ Big N E) {Q : Finset V}
    (hQc : Q.card = N) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E N u) {w : V}
    (hS : tailsK N E Q = {w}) :
    ∃ H : Finset V, H.card + 3 = N ∧
      ∀ a ∈ H, Top N E a ∧ b2_CfgK N E Q w a := by
  have hN := hM.size
  have hwT : w ∈ tailsK N E Q := by
    rw [hS]
    exact mem_singleton_self w
  have hwQ : w ∉ Q := tails_notMemK hwT
  have hwr : Rem E N w := tails_remK hM hQr hwT
  have hw6 : (E.filter fun e => w ∈ e).card ≤ (N+1) := hM.bound w hwr
  have h3 := clique_three_lowK hM hQc hQ hQr

  have hLsub : ((Q.filter fun u => hdeg E u = N).image fun u => ({u, w} : Finset V)) ⊆
      (E.filter fun e => w ∈ e).filter fun e => ¬ Disjoint e Q := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(b2_lowK hM hQc hQ hQr hS huQ hu5).1, by simp⟩, ?_⟩
    rw [not_disjoint_iff]
    exact ⟨u, by simp, huQ⟩
  have hLcard : ((Q.filter fun u => hdeg E u = N).image fun u => ({u, w} : Finset V)).card
      = (Q.filter fun u => hdeg E u = N).card := by
    apply card_image_of_injOn
    intro u hu u' _ h
    have huQ : u ∈ Q := (mem_filter.mp (mem_coe.mp hu)).1
    have h' : ({w, u} : Finset V) = {w, u'} := by
      rw [pair_comm w u, pair_comm w u']
      exact h
    exact b2_pair_inj (fun h'' : u = w => hwQ (h'' ▸ huQ)) h'
  have hsplit := card_filter_add_card_filter_not (s := E.filter fun e => w ∈ e)
    (fun e => Disjoint e Q)

  have hex : ∃ a ∈ Q, ({a, w} : Finset V) ∉ E := by
    by_contra hno
    have hall : ∀ u ∈ Q, ({u, w} : Finset V) ∈ E := by
      intro u hu
      by_contra hn
      exact hno ⟨u, hu, hn⟩
    refine notBig ⟨insert w Q, ?_, ?_⟩
    · rw [card_insert_of_notMem hwQ, hQc]
    · intro u hu v hv huv
      rcases mem_insert.mp hu with hu | hu
      · rcases mem_insert.mp hv with hv | hv
        · exact absurd (hu.trans hv.symm) huv
        · rw [hu, pair_comm]
          exact hall v hv
      · rcases mem_insert.mp hv with hv | hv
        · rw [hv]
          exact hall u hu
        · exact hQ u hu v hv huv
  obtain ⟨a₀, ha₀, ha₀w⟩ := hex
  have hopt := b2_optsK hM hQc hQ hQr hS ha₀ ha₀w
  have hG := b2_inter_cardK hM hQc hQ hQr ha₀
  have h4 := card_le_card hLsub
  rw [hLcard] at h4
  have hDw : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card = N - 2 := by omega
  have hL3 : (Q.filter fun u => hdeg E u = N).card = 3 := by omega
  have hw6' : hdeg E w = (N+1) := by
    show (E.filter fun e => w ∈ e).card = (N+1)
    omega
  have hMeq := eq_of_subset_of_card_le hLsub (by
    rw [hLcard]
    omega)
  obtain ⟨u₀, hu₀⟩ : (Q.filter fun u => hdeg E u = N).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨hu₀Q, hu₀N⟩ := mem_filter.mp hu₀
  have hcfg : ∀ h ∈ Q, ¬ hdeg E h = N → b2_CfgK N E Q w h := by
    intro h hh hh5
    refine ⟨hM, hQc, hQ, hQr, hwQ, hh, ⟨u₀, hu₀Q, (b2_lowK hM hQc hQ hQr hS hu₀Q hu₀N).2⟩,
      ?_, hDw⟩
    intro g hg hgQ hwg
    have hhg := mem_of_inter_eq hgQ
    have hgM : g ∈ (E.filter fun e => w ∈ e).filter fun e => ¬ Disjoint e Q :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hg, hwg⟩, not_disjoint_iff.mpr ⟨h, hhg, hh⟩⟩
    rw [← hMeq] at hgM
    obtain ⟨u', hu', hgeq⟩ := mem_image.mp hgM
    obtain ⟨-, hu'N⟩ := mem_filter.mp hu'
    rw [← hgeq, mem_insert, mem_singleton] at hhg
    rcases hhg with h1 | h1
    · exact hh5 (h1 ▸ hu'N)
    · exact hwQ (h1 ▸ hh)
  have hHc : (Q.filter fun u => ¬ hdeg E u = N).card + 3 = N := by
    have := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = N)
    omega
  refine ⟨_,hHc,?_⟩
  intro a ha
  obtain ⟨haQ,ha5⟩ := mem_filter.mp ha
  exact ⟨⟨hQr a haQ,(rem_degK hM (hQr a haQ)).resolve_left ha5⟩,hcfg a haQ ha5⟩

variable {Q : Finset V} {w a : V}

theorem b2_J_disjK (cfg : b2_CfgK N E Q w a) {g : Finset V} (hg : g ∈ b2_J E Q w a) :
    Disjoint g Q := by
  rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
  · exact h.2
  · rw [disjoint_left]
    intro x hx hxQ
    rw [hge] at hx
    rcases mem_insert.mp hx with hx | hx
    · exact cfg.hwQ (hx ▸ hxQ)
    · have hmem : x ∈ e ∩ Q := mem_inter.mpr ⟨(mem_erase.mp hx).2, hxQ⟩
      rw [heQ, mem_singleton] at hmem
      exact (mem_erase.mp hx).1 hmem

theorem b2_J_wfK (cfg : b2_CfgK N E Q w a) : WF (b2_J E Q w a) := by
  intro g hg
  rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
  · exact cfg.hM.wellFormed g h.1
  · have hwe := cfg.high e he heQ
    rw [hge, card_insert_of_notMem (fun h => hwe (mem_erase.mp h).2),
      card_erase_of_mem (mem_of_inter_eq heQ)]
    have := cfg.hM.wellFormed e he
    omega

theorem b2_liftK (cfg : b2_CfgK N E Q w a) {X : Finset V} (hwX : w ∉ X) {c : V → ℕ}
    (hc1 : ∀ v, c v < N)
    (hc2 : ∀ g ∈ b2_J E Q w a, Disjoint g X → ∃ x ∈ g, ∃ y ∈ g, c x ≠ c y) :
    HCol (E.filter fun e => Disjoint e X) N := by
  refine clique_extendK cfg.hM cfg.hQc cfg.hQ cfg.hQr (filter_subset _ _) hc1 ?_ ?_
  · intro e he hd
    obtain ⟨heE, heX⟩ := mem_filter.mp he
    exact hc2 e (b2_mem_J.mpr (Or.inl ⟨heE, hd⟩)) heX
  · rintro ⟨d, -, hall⟩
    obtain ⟨u, hu, hlow⟩ := cfg.low
    obtain ⟨e, he, heQ, hcol⟩ := hall u hu
    have heq := hlow e (mem_filter.mp he).1 heQ
    have hwu : w ≠ u := fun h => cfg.hwQ (h ▸ hu)
    have hcw : c w = d := hcol w (by rw [heq]; simp) hwu
    obtain ⟨g, hg, hgQ, hgcol⟩ := hall a cfg.haQ
    obtain ⟨hgE, hgX⟩ := mem_filter.mp hg
    have hJ : insert w (g.erase a) ∈ b2_J E Q w a :=
      b2_mem_J.mpr (Or.inr ⟨g, hgE, hgQ, rfl⟩)
    have hdis : Disjoint (insert w (g.erase a)) X := by
      rw [disjoint_left]
      intro x hx hxX
      rcases mem_insert.mp hx with hx | hx
      · exact hwX (hx ▸ hxX)
      · exact disjoint_left.mp hgX (mem_erase.mp hx).2 hxX
    obtain ⟨x, hx, y, hy, hxy⟩ := hc2 _ hJ hdis
    have hall' : ∀ p ∈ insert w (g.erase a), c p = d := by
      intro p hp
      rcases mem_insert.mp hp with hp | hp
      · rw [hp]
        exact hcw
      · exact hgcol p (mem_erase.mp hp).2 (mem_erase.mp hp).1
    exact hxy ((hall' x hx).trans (hall' y hy).symm)

theorem b2_J_ncolK (cfg : b2_CfgK N E Q w a) : ¬ HCol (b2_J E Q w a) N := by
  rintro ⟨c, hc1, hc2⟩
  have h := b2_liftK cfg (X := ∅) (notMem_empty w) hc1 (fun g hg _ => hc2 g hg)
  refine cfg.hM.failure (h.mono ?_)
  intro e he
  exact mem_filter.mpr ⟨he, disjoint_empty_right e⟩

theorem b2_J_remK (cfg : b2_CfgK N E Q w a) {v : V} (hv : v ≠ w)
    (hr : Rem (b2_J E Q w a) N v) : Rem E N v := by
  obtain ⟨c, hc1, hc2⟩ := hr
  have h := b2_liftK cfg (X := {v}) (fun h => hv (mem_singleton.mp h).symm) hc1
    (fun g hg hd => hc2 g (mem_del.mpr ⟨hg, disjoint_singleton_right.mp hd⟩))
  show HCol (del E v) N
  refine h.mono ?_
  intro e he
  obtain ⟨heE, hve⟩ := mem_del.mp he
  exact mem_filter.mpr ⟨heE, disjoint_singleton_right.mpr hve⟩

theorem b2_J_rem_wK (cfg : b2_CfgK N E Q w a) : Rem (b2_J E Q w a) N w := by
  obtain ⟨c, hc1, hc2⟩ := clique_exists_colK cfg.hM cfg.hQc cfg.hQr
  refine ⟨c, hc1, fun g hg => ?_⟩
  obtain ⟨hgJ, hwg⟩ := mem_del.mp hg
  obtain ⟨hgE, hgd⟩ := b2_J_now hgJ hwg
  exact hc2 g hgE hgd

theorem b2_J_deg_wK (cfg : b2_CfgK N E Q w a) : hdeg (b2_J E Q w a) w = N := by
  have hN := cfg.hM.size
  have h1 : N ≤ ((b2_J E Q w a).filter fun e => w ∈ e).card :=
    le_hdeg_of_rem (b2_J_wfK cfg) (b2_J_ncolK cfg) (b2_J_rem_wK cfg)
  have hsub : ((b2_J E Q w a).filter fun e => w ∈ e) ⊆
      ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q) ∪
        (E.filter fun e => e ∩ Q = {a}).image fun e => insert w (e.erase a) := by
    intro g hg
    obtain ⟨hgJ, hwg⟩ := mem_filter.mp hg
    rcases b2_mem_J.mp hgJ with h | ⟨e, he, heQ, hge⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h.1, hwg⟩, h.2⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, heQ⟩, hge.symm⟩)
  have h2 := card_le_card hsub
  have h3 := card_union_le ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q)
    ((E.filter fun e => e ∩ Q = {a}).image fun e => insert w (e.erase a))
  have h4 : ((E.filter fun e => e ∩ Q = {a}).image fun e => insert w (e.erase a)).card ≤
      (E.filter fun e => e ∩ Q = {a}).card := card_image_le
  have h5 := b2_inter_cardK cfg.hM cfg.hQc cfg.hQ cfg.hQr cfg.haQ
  have h6 := cfg.Dw
  show ((b2_J E Q w a).filter fun e => w ∈ e).card = N
  omega

theorem b2_J_deg_leK (cfg : b2_CfgK N E Q w a) {v : V} (hv : v ≠ w) :
    hdeg (b2_J E Q w a) v ≤ hdeg E v := by
  have hsub : ((b2_J E Q w a).filter fun e => v ∈ e) ⊆
      ((E.filter fun e => Disjoint e Q).filter fun e => v ∈ e) ∪
        ((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e).image
          fun e => insert w (e.erase a) := by
    intro g hg
    obtain ⟨hgJ, hvg⟩ := mem_filter.mp hg
    rcases b2_mem_J.mp hgJ with h | ⟨e, he, heQ, hge⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr h, hvg⟩)
    · refine mem_union_right _ (mem_image.mpr
        ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨he, heQ⟩, ?_⟩, hge.symm⟩)
      rw [hge] at hvg
      exact (mem_erase.mp ((mem_insert.mp hvg).resolve_left hv)).2
  have h2 := card_le_card hsub
  have h3 := card_union_le ((E.filter fun e => Disjoint e Q).filter fun e => v ∈ e)
    (((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e).image
      fun e => insert w (e.erase a))
  have h4 : (((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e).image
      fun e => insert w (e.erase a)).card ≤
      ((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e).card := card_image_le
  have hdisj : Disjoint ((E.filter fun e => Disjoint e Q).filter fun e => v ∈ e)
      ((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e) := by
    rw [disjoint_left]
    intro e h1 h2
    have hd := (mem_filter.mp (mem_filter.mp h1).1).2
    have hQa := (mem_filter.mp (mem_filter.mp h2).1).2
    exact disjoint_left.mp hd (mem_of_inter_eq hQa) cfg.haQ
  have h5 : (((E.filter fun e => Disjoint e Q).filter fun e => v ∈ e) ∪
      ((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e)).card ≤
      (E.filter fun e => v ∈ e).card := by
    apply card_le_card
    intro e he
    rcases mem_union.mp he with h | h
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
  rw [card_union_of_disjoint hdisj] at h5
  show ((b2_J E Q w a).filter fun e => v ∈ e).card ≤ (E.filter fun e => v ∈ e).card
  omega

theorem b2_J_mhypK (cfg : b2_CfgK N E Q w a) :
    Limit N (b2_J E Q w a) ∧ Below N (b2_J E Q w a) E := by
  have hw5 := b2_J_deg_wK cfg
  have key : ∀ v, Rem (b2_J E Q w a) N v → hdeg (b2_J E Q w a) v = (N+1) →
      v ≠ w ∧ Rem E N v ∧ hdeg E v = (N+1) := by
    intro v hr h6
    have hvw : v ≠ w := by
      intro h
      rw [h] at h6
      omega
    have hrE := b2_J_remK cfg hvw hr
    have h1 := b2_J_deg_leK cfg hvw
    have h2 := cfg.hM.bound v hrE
    exact ⟨hvw, hrE, by omega⟩
  refine ⟨⟨cfg.hM.size,b2_J_wfK cfg, b2_J_ncolK cfg, ⟨w, b2_J_rem_wK cfg⟩, ?_⟩, ?_⟩
  · intro v hr
    by_cases hvw : v = w
    · rw [hvw, hw5]
      omega
    · have h1 := b2_J_deg_leK cfg hvw
      have h2 := cfg.hM.bound v (b2_J_remK cfg hvw hr)
      omega
  · refine ⟨fun _ h => (key _ h.1 h.2).2,?_⟩
    have out {x} (h : Top N (b2_J E Q w a) x) : x ∉ Q := by
      have hn := cfg.hM.size
      obtain ⟨e,he,hxe⟩ := mem_verts.mp (hdeg_pos_iff.mp (show 0 < hdeg (b2_J E Q w a) x by rw [h.2]; omega))
      exact fun hx => disjoint_left.mp (b2_J_disjK cfg he) hxe hx
    intro x y hx hy
    constructor
    · intro ad
      exact ⟨ad.1,b2_J_pair ad.2 (key _ hx.1 hx.2).1 (key _ hy.1 hy.2).1⟩
    · intro ad
      refine ⟨ad.1,b2_mem_J.mpr (Or.inl ⟨ad.2,?_⟩)⟩
      simp [disjoint_left,out hx,out hy]

theorem b2_J_vertsK (cfg : b2_CfgK N E Q w a) :
    (verts (b2_J E Q w a)).card < (verts E).card := by
  have hN := cfg.hM.size
  have haV : a ∈ verts E := by
    apply hdeg_pos_iff.mp
    have := le_hdeg_of_rem cfg.hM.wellFormed cfg.hM.failure (cfg.hQr a cfg.haQ)
    omega
  have hwV : w ∈ verts E := by
    obtain ⟨g, hg⟩ : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).Nonempty := by
      rw [← card_pos, cfg.Dw]
      omega
    obtain ⟨hg1, -⟩ := mem_filter.mp hg
    exact mem_verts.mpr ⟨g, (mem_filter.mp hg1).1, (mem_filter.mp hg1).2⟩
  have hsub : verts (b2_J E Q w a) ⊆ (verts E).erase a := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := mem_verts.mp hx
    refine mem_erase.mpr
      ⟨fun h : x = a => disjoint_left.mp (b2_J_disjK cfg hg) hxg (h ▸ cfg.haQ), ?_⟩
    rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
    · exact mem_verts.mpr ⟨g, h.1, hxg⟩
    · rw [hge] at hxg
      rcases mem_insert.mp hxg with hxw | hxe
      · rw [hxw]
        exact hwV
      · exact mem_verts.mpr ⟨e, he, (mem_erase.mp hxe).2⟩
  exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem haV)

theorem b2_reduceK (cfg : b2_CfgK N E Q w a) (notBig : ¬ Big N E) (IH : Smaller N E) :
    ∃ K : Finset V, K.card = N ∧ OClique E K ∧ (∀ k ∈ K, Rem E N k ∧ k ∉ Q ∧ k ≠ w) ∧
      (∀ y, y ∉ Q → ({w, y} : Finset V) ∈ E → y ∈ K) ∧
      ((K.filter fun y => ({w,y} : Finset V) ∈ E).card = N - 2) ∧
      ∀ k ∈ K, ({w, k} : Finset V) ∈ E ∨ ({a, k} : Finset V) ∈ E := by
  obtain ⟨lim,below⟩ := b2_J_mhypK cfg
  obtain ⟨K, hKc, hK⟩ := IH _ (b2_J_vertsK cfg) lim below
  have hwK : w ∈ K := by
    by_contra hwK
    exact notBig ⟨K, hKc, fun u hu v hv huv => b2_J_pair (hK u hu v hv huv)
      (fun h : u = w => hwK (h ▸ hu)) (fun h : v = w => hwK (h ▸ hv))⟩
  have hK'c : (K.erase w).card = N := by
    rw [card_erase_of_mem hwK, hKc, Nat.add_sub_cancel]
  have hwK' : w ∉ K.erase w := notMem_erase w K
  have hstar : ∀ k ∈ K.erase w, ({w, k} : Finset V) ∈ b2_J E Q w a := fun k hk =>
    hK w hwK k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm
  have hall : ∀ g ∈ b2_J E Q w a, w ∈ g → ∃ k ∈ K.erase w, g = {w, k} := fun g hg hwg =>
    b2_star_eq hwK' hstar (by rw [b2_J_deg_wK cfg, hK'c]) hg hwg
  have hDw : ∀ g ∈ (E.filter fun e => w ∈ e).filter fun e => Disjoint e Q,
      ∃ k ∈ K.erase w, g = {w, k} := by
    intro g hg
    obtain ⟨hg1, hgd⟩ := mem_filter.mp hg
    obtain ⟨hgE, hwg⟩ := mem_filter.mp hg1
    exact hall g (b2_mem_J.mpr (Or.inl ⟨hgE, hgd⟩)) hwg
  let Y := (K.erase w).filter fun y => ({w,y} : Finset V) ∈ E
  have hY : (Y.image fun k => ({w,k} : Finset V)) =
      (E.filter fun e => w ∈ e).filter fun e => Disjoint e Q := by
    ext g
    constructor
    · intro hg
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hg
      obtain ⟨hk,ed⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ed,by simp⟩,b2_J_disjK cfg (hstar k hk)⟩
    · intro hg
      obtain ⟨k,hk,e⟩ := hDw g hg
      subst g
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,(mem_filter.mp (mem_filter.mp hg).1).1⟩,rfl⟩
  have wy : w ∉ Y := fun h => hwK' (mem_filter.mp h).1
  have eq := congrArg card hY
  rw [b2_star_card wy,cfg.Dw] at eq
  refine ⟨K.erase w, hK'c, ?_, ?_, ?_, eq, ?_⟩
  · intro u hu v hv huv
    exact b2_J_pair (hK u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv) (mem_erase.mp hu).1
      (mem_erase.mp hv).1
  · intro k hk
    have hkw := (mem_erase.mp hk).1
    refine ⟨b2_J_remK cfg hkw (rem_of_edge (b2_J_wfK cfg) (b2_J_ncolK cfg) (b2_J_rem_wK cfg)
      (b2_J_deg_wK cfg).le (hstar k hk) (by simp) (by simp) hkw), ?_, hkw⟩
    intro hkQ
    exact disjoint_left.mp (b2_J_disjK cfg (hstar k hk)) (by simp) hkQ
  · intro y hyQ hy
    have hd : Disjoint ({w, y} : Finset V) Q := by
      rw [disjoint_left]
      intro x hx hxQ
      rw [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx
      · exact cfg.hwQ (hx ▸ hxQ)
      · exact hyQ (hx ▸ hxQ)
    obtain ⟨k, hk, hkeq⟩ := hDw _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hy, by simp⟩, hd⟩)
    have hyw : y ≠ w := by
      intro h
      have h2 := cfg.hM.wellFormed _ hy
      rw [h] at h2
      simp at h2
    rw [b2_pair_inj hyw hkeq]
    exact hk
  · intro k hk
    rcases b2_mem_J.mp (hstar k hk) with h | ⟨e, he, heQ, heq⟩
    · exact Or.inl h.1
    · right
      have hwe := cfg.high e he heQ
      have hkw := (mem_erase.mp hk).1
      have hL : ({w, k} : Finset V).erase w = {k} :=
        erase_insert (fun h => hkw (mem_singleton.mp h).symm)
      have hR : (insert w (e.erase a)).erase w = e.erase a :=
        erase_insert (fun h => hwe (mem_erase.mp h).2)
      have h1 : e.erase a = {k} := by
        rw [← hR, ← heq, hL]
      have h2 : insert a (e.erase a) = e := insert_erase (mem_of_inter_eq heQ)
      rw [h1] at h2
      rw [h2]
      exact he

theorem tails_single_falseK (hM : Inputs N E) (notBig : ¬ Big N E) (IH : Smaller N E) {Q : Finset V}
    (hQc : Q.card = N) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E N u) {w : V}
    (hS : tailsK N E Q = {w}) : False := by
  have hN := hM.size
  obtain ⟨H,hH,info⟩ := b2_partAK hM notBig hQc hQ hQr hS
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < H.card by omega)
  have cfga := (info _ ha).2
  have cfgb := (info _ hb).2
  obtain ⟨K₁, hK₁c, hK₁, hK₁r, -, s, -⟩ := b2_reduceK cfga notBig IH
  obtain ⟨K₂, hK₂c, hK₂, hK₂r, hK₂Y, t, -⟩ := b2_reduceK cfgb notBig IH
  obtain ⟨y,hy',hy5⟩ := clique_low_of_cardK hM hK₁ (fun k hk => (hK₁r k hk).1)
    (filter_subset (fun y => ({w,y} : Finset V) ∈ E) K₁) (by omega)
  obtain ⟨hy,hwy⟩ := mem_filter.mp hy'
  have haQ := cfga.haQ
  have hbQ := cfgb.haQ
  have hyQ := (hK₁r y hy).2.1
  have hyw := (hK₁r y hy).2.2
  have hyK₂ : y ∈ K₂ := hK₂Y y hyQ hwy
  obtain ⟨z,hz,miss⟩ := exists_mem_notMem_of_card_lt_card (show
    (K₂.filter fun y => ({w,y} : Finset V) ∈ E).card < K₂.card by omega)
  have hwz : ({w,z} : Finset V) ∉ E := fun e => miss (mem_filter.mpr ⟨hz,e⟩)
  have same {d} (hd : d ∈ H) : ({d,z} : Finset V) ∈ E := by
    obtain ⟨K,n,hkK,kr,ky,_,cover⟩ := b2_reduceK (info d hd).2 notBig IH
    have hyK := ky y hyQ hwy
    have hzy : z ≠ y := by
      intro h
      rw [h] at hwz
      exact hwz hwy
    have hyz : ({y, z} : Finset V) ∈ E := hK₂ y hyK₂ z hz hzy.symm

    have hSy : y ∉ insert w (K.erase y) := by
      simp only [mem_insert, mem_erase, not_or]
      exact ⟨hyw, fun h => h.1 rfl⟩
    have hSE : ∀ k ∈ insert w (K.erase y), ({y, k} : Finset V) ∈ E := by
      intro k hk
      rcases mem_insert.mp hk with hk | hk
      · rw [hk, pair_comm]
        exact hwy
      · exact hkK y hyK k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm
    have hSc : (insert w (K.erase y)).card = N := by
      have h1 : w ∉ K.erase y := fun h => (kr w (mem_erase.mp h).2).2.2 rfl
      have h2 := card_insert_of_notMem h1
      have h3 := card_erase_of_mem hyK
      omega
    obtain ⟨k, hk, hkeq⟩ := b2_star_eq hSy hSE (by rw [hSc, hy5]) hyz (by simp)
    have hzk : z = k := b2_pair_inj hzy hkeq
    have hzK : z ∈ K := by
      rw [← hzk] at hk
      rcases mem_insert.mp hk with h | h
      · exact absurd h (hK₂r z hz).2.2
      · exact (mem_erase.mp h).2
    exact (cover z hzK).resolve_left hwz
  have hzQ := (hK₂r z hz).2.1
  have hzH : z ∉ H := fun h => hzQ (info _ h).2.haQ
  have haz := same ha
  have hbz := same hb
  have htop : Top N E z := by
    have hza : z ≠ a := fun e => hzH (e ▸ ha)
    have hzb : z ≠ b := fun e => hzH (e ▸ hb)
    have hza' : ({z, a} : Finset V) ∈ E := by
      rw [pair_comm]
      exact haz
    have hzb' : ({z, b} : Finset V) ∈ E := by
      rw [pair_comm]
      exact hbz

    have hS'z : z ∉ insert a (insert b (K₂.erase z)) := by
      simp only [mem_insert, mem_erase, not_or]
      exact ⟨hza, hzb, fun h => h.1 rfl⟩
    have hS'E : ∀ k ∈ insert a (insert b (K₂.erase z)), ({z, k} : Finset V) ∈ E := by
      intro k hk
      rcases mem_insert.mp hk with hk | hk
      · rw [hk]
        exact hza'
      · rcases mem_insert.mp hk with hk | hk
        · rw [hk]
          exact hzb'
        · exact hK₂ z hz k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm
    have hS'c : (insert a (insert b (K₂.erase z))).card = (N+1) := by
      have h1 : b ∉ K₂.erase z := fun h => (hK₂r b (mem_erase.mp h).2).2.1 hbQ
      have h2 : a ∉ insert b (K₂.erase z) := by
        intro h
        rcases mem_insert.mp h with h | h
        · exact hab h
        · exact (hK₂r a (mem_erase.mp h).2).2.1 haQ
      have h3 := card_insert_of_notMem h2
      have h4 := card_insert_of_notMem h1
      have h5 := card_erase_of_mem hz
      omega
    have h6 := b2_star_le hS'z hS'E
    have h6' := hM.bound z (hK₂r z hz).1
    have hz6 : hdeg E z = (N+1) := by omega
    exact ⟨(hK₂r z hz).1,hz6⟩
  have clique : OClique E (insert z H) := by
    intro u hu v hv ne
    rcases mem_insert.mp hu with eu|hu' <;> rcases mem_insert.mp hv with ev|hv'
    · exact (ne (eu.trans ev.symm)).elim
    · rw [eu,pair_comm]
      exact same hv'
    · rw [ev]
      exact same hu'
    · exact hQ _ (info _ hu').2.haQ _ (info _ hv').2.haQ ne
  have count := hM.small _ clique (fun u h =>
    (mem_insert.mp h).elim (fun eq => eq.symm ▸ htop) (fun i => (info _ i).1))
  rw [card_insert_of_notMem hzH] at count
  omega

theorem reductionK (hM : Inputs N E) (IH : Smaller N E) {Q : Finset V}
    (hQc : Q.card = N) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E N u) : Big N E := by
  by_contra notBig
  have p := tails_card_le_oneK hM notBig IH hQc hQ hQr
  have q := card_pos.mpr (tails_nonemptyK hM hQc hQ hQr)
  obtain ⟨_,eq⟩ := card_eq_one.mp (show (tailsK N E Q).card = 1 by omega)
  exact tails_single_falseK hM notBig IH hQc hQ hQr eq

def CandK (N : ℕ) (E : Finset (Finset V)) (X : Finset V) : Prop :=
  X ⊆ verts E ∧ (∀ e ∈ E, ¬ e ⊆ X) ∧ ∃ d, Rem (inside E (verts E \ X)) N d

theorem exists_candK (hM : Limit (N+1) E) : ∃ X, CandK N E X := by
  have hN := hM.size
  obtain ⟨v, c, hc1, hc2⟩ := hM.removable
  refine ⟨((verts E).erase v).filter (fun u => c u = N), ?_, ?_, v, ?_⟩
  · exact (filter_subset _ _).trans (erase_subset _ _)
  · intro e he hsub
    have hv : v ∉ e := fun hv => (mem_erase.mp (mem_filter.mp (hsub hv)).1).1 rfl
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 e (mem_del.mpr ⟨he, hv⟩)
    exact hab ((mem_filter.mp (hsub ha)).2.trans (mem_filter.mp (hsub hb)).2.symm)
  · unfold Rem
    rw [del_inside]
    refine ⟨fun u => if c u < N then c u else 0, fun u => ?_, fun e he => ?_⟩
    · by_cases h : c u < N
      · simp only [h, ite_true]
      · simp only [h, ite_false]
        omega
    · obtain ⟨heE, hsub⟩ := mem_inside.mp he
      have hlt : ∀ x ∈ e, c x < N := by
        intro x hx
        have h1 := mem_erase.mp (hsub hx)
        have h2 := mem_sdiff.mp h1.2
        have h3 : c x ≠ N := fun h => h2.2 (mem_filter.mpr ⟨mem_erase.mpr ⟨h1.1, h2.1⟩, h⟩)
        have := hc1 x
        omega
      have hv : v ∉ e := fun hv => (mem_erase.mp (hsub hv)).1 rfl
      obtain ⟨a, ha, b, hb, hab⟩ := hc2 e (mem_del.mpr ⟨heE, hv⟩)
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [hlt a ha, hlt b hb, ite_true]
      exact hab

theorem ncol_sideK (hM : Limit (N+1) E) {X : Finset V} (hsub : X ⊆ verts E)
    (hind : ∀ e ∈ E, ¬ e ⊆ X) : ¬ HCol (inside E (verts E \ X)) N := by
  intro h
  refine hM.failure (hcol_add (a := N) (b := 1) h (hcol_one_of_indep hind) ?_ sdiff_disjoint
    (by omega))
  intro e he
  rw [sdiff_union_of_subset hsub]
  exact subset_verts he

theorem rem_liftK {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) N v) : Rem E (N+1) v := by
  unfold Rem at hr ⊢
  rw [del_inside] at hr
  refine hcol_add (a := N) (b := 1) (X := (verts E \ X).erase v) (Y := X) (hr.mono ?_) ?_ ?_ ?_
    (by omega)
  · exact fun e he => mem_inside.mpr ⟨(mem_del.mp (mem_inside.mp he).1).1, (mem_inside.mp he).2⟩
  · exact hcol_one_of_indep fun e he => hind e (mem_del.mp he).1
  · intro e he x hx
    obtain ⟨heE, hve⟩ := mem_del.mp he
    by_cases hxX : x ∈ X
    · exact mem_union_right _ hxX
    · exact mem_union_left _ (mem_erase.mpr ⟨fun h : x = v => hve (h ▸ hx),
        mem_sdiff.mpr ⟨subset_verts heE hx, hxX⟩⟩)
  · exact disjoint_left.mpr fun x hx hxX => (mem_sdiff.mp (mem_erase.mp hx).2).2 hxX

theorem edge_of_remK (hM : Limit (N+1) E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) N v) : ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X := by
  by_contra hno
  have hno' : ∀ e ∈ E, v ∈ e → ¬ e.erase v ⊆ X := fun e he hv hs => hno ⟨e, he, hv, hs⟩
  unfold Rem at hr
  rw [del_inside] at hr
  refine hM.failure (hcol_add (a := N) (b := 1) (X := (verts E \ X).erase v) (Y := insert v X) hr
    (hcol_one_of_indep ?_) ?_ ?_ (by omega))
  · intro e he hsub
    by_cases hv : v ∈ e
    · exact hno' e he hv fun x hx =>
        (mem_insert.mp (hsub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    · exact hind e he fun x hx =>
        (mem_insert.mp (hsub hx)).resolve_left fun h : x = v => hv (h ▸ hx)
  · intro e he x hx
    by_cases hxv : x = v
    · exact mem_union_right _ (hxv ▸ mem_insert_self _ _)
    · by_cases hxX : x ∈ X
      · exact mem_union_right _ (mem_insert_of_mem hxX)
      · exact mem_union_left _ (mem_erase.mpr ⟨hxv, mem_sdiff.mpr ⟨subset_verts he hx, hxX⟩⟩)
  · refine disjoint_left.mpr fun x hx hxX => ?_
    rcases mem_insert.mp hxX with h | h
    · exact (mem_erase.mp hx).1 h
    · exact (mem_sdiff.mp (mem_erase.mp hx).2).2 h

theorem rem_memK (hM : Limit (N+1) E) {X : Finset V} {v : V} (hsub : X ⊆ verts E)
    (hind : ∀ e ∈ E, ¬ e ⊆ X) (hr : Rem (inside E (verts E \ X)) N v) : v ∈ verts E \ X := by
  have hN := hM.size
  have h4 := le_hdeg_of_rem (hM.wellFormed.mono (inside_subset _ _)) (ncol_sideK hM hsub hind) hr
  obtain ⟨e, he, hve⟩ := mem_verts.mp (hdeg_pos_iff.mp (lt_of_lt_of_le (by omega) h4))
  exact (mem_inside.mp he).2 hve

theorem hdeg_side_succK (hM : Limit (N+1) E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) N v) :
    hdeg (inside E (verts E \ X)) v + 1 ≤ hdeg E v := by
  obtain ⟨e, he, hv, hs⟩ := edge_of_remK hM hind hr
  exact hdeg_succ_le (inside_subset _ _) he
    (fun h => edge_not_inside hM.wellFormed he hv hs (mem_inside.mp h).2) hv

theorem trade_edgeK (hM : Limit (N+1) E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) N v) (hd : hdeg (inside E (verts E \ X)) v = (N+1)) :
    hdeg E v = (N+1+1) ∧ ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X ∧
      ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X := by
  have h6 : hdeg E v = (N+1+1) := by
    have h1 := hdeg_side_succK hM hind hr
    have h2 := hM.bound v (rem_liftK hind hr)
    omega
  obtain ⟨e, he, hv, hs⟩ := edge_of_remK hM hind hr
  refine ⟨h6, e, he, hv, hs, fun g hg hvg hge => ?_⟩
  by_contra hns
  have hsubset : (inside E (verts E \ X)).filter (fun f => v ∈ f)
      ⊆ ((E.filter fun f => v ∈ f).erase e).erase g := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
    obtain ⟨hfE, hfs⟩ := mem_inside.mp hf1
    exact mem_erase.mpr ⟨fun h : f = g => hns (h ▸ hfs),
      mem_erase.mpr ⟨fun h : f = e => edge_not_inside hM.wellFormed he hv hs (h ▸ hfs),
        mem_filter.mpr ⟨hfE, hf2⟩⟩⟩
  have hcard := card_le_card hsubset
  have hge' : g ∈ (E.filter fun f => v ∈ f).erase e :=
    mem_erase.mpr ⟨hge, mem_filter.mpr ⟨hg, hvg⟩⟩
  rw [card_erase_of_mem hge', card_erase_of_mem (mem_filter.mpr ⟨he, hv⟩)] at hcard
  unfold hdeg at hd h6
  omega

theorem trade_candK (hM : Limit (N+1) E) {X e : Finset V} {v w : V} (hsub : X ⊆ verts E)
    (hind : ∀ e ∈ E, ¬ e ⊆ X) (hr : Rem (inside E (verts E \ X)) N v)
    (hvD : v ∈ verts E \ X) (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v) :
    CandK N E (insert v (X.erase w)) ∧ (insert v (X.erase w)).card = X.card := by
  have hwX : w ∈ X := hs (mem_erase.mpr ⟨hwv, hw⟩)
  have hvX : v ∉ X := (mem_sdiff.mp hvD).2
  refine ⟨⟨?_, ?_, w, ?_⟩, ?_⟩
  · exact insert_subset (mem_sdiff.mp hvD).1 ((erase_subset _ _).trans hsub)
  · intro e' he' hsub'
    by_cases hve' : v ∈ e'
    · by_cases hee : e' = e
      · rcases mem_insert.mp (hsub' (hee ▸ hw)) with h | h
        · exact hwv h
        · exact (mem_erase.mp h).1 rfl
      · obtain ⟨h1, h2⟩ := pick_spec (hM.wellFormed e' he') hve'
        have h3 := (mem_insert.mp (hsub' h1)).resolve_left h2
        exact (mem_sdiff.mp (hoth e' he' hve' hee h1)).2 (mem_erase.mp h3).2
    · exact hind e' he' fun x hx =>
        (mem_erase.mp ((mem_insert.mp (hsub' hx)).resolve_left
          fun h : x = v => hve' (h ▸ hx))).2
  · unfold Rem at hr ⊢
    rw [del_inside] at hr ⊢
    have heq : (verts E \ insert v (X.erase w)).erase w = (verts E \ X).erase v := by
      ext x
      simp only [mem_erase, mem_sdiff, mem_insert]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun h => h3 (Or.inl h), h2, fun h => h3 (Or.inr ⟨h1, h⟩)⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun h : x = w => h3 (h ▸ hwX), h2, fun h => h.elim h1 fun h' => h3 h'.2⟩
    rw [heq]
    exact hr
  · rw [card_insert_of_notMem (fun h => hvX (mem_erase.mp h).2), card_erase_of_mem hwX]
    have := card_pos.mpr ⟨w, hwX⟩
    omega

open Classical in

noncomputable def hcountK (N : ℕ) (E : Finset (Finset V)) (X : Finset V) : ℕ :=
  (X.filter fun v => Top (N+1) E v).card

theorem hcount_swap_eqK {X : Finset V} {v w : V} (hvX : v ∉ X) (hwX : w ∈ X) (hv : Top (N+1) E v)
    (hw : Top (N+1) E w) : hcountK N E (insert v (X.erase w)) = hcountK N E X := by
  classical
  unfold hcountK
  have hwm : w ∈ X.filter fun u => Top (N+1) E u := mem_filter.mpr ⟨hwX, hw⟩
  have hvm : v ∉ (X.filter fun u => Top (N+1) E u).erase w :=
    fun h => hvX (mem_filter.mp (mem_erase.mp h).2).1
  rw [filter_insert, ite_eq_left hv, filter_erase, card_insert_of_notMem hvm, card_erase_of_mem hwm]
  have := card_pos.mpr ⟨w, hwm⟩
  omega

theorem hcount_swap_ltK {X : Finset V} {v w : V} (hvX : v ∉ X) (hv : Top (N+1) E v)
    (hw : ¬ Top (N+1) E w) : hcountK N E X < hcountK N E (insert v (X.erase w)) := by
  classical
  unfold hcountK
  have hwm : w ∉ X.filter fun u => Top (N+1) E u := fun h => hw (mem_filter.mp h).2
  have hvm : v ∉ X.filter fun u => Top (N+1) E u := fun h => hvX (mem_filter.mp h).1
  rw [filter_insert, ite_eq_left hv, filter_erase, erase_eq_of_notMem hwm, card_insert_of_notMem hvm]
  omega

def Cl1K (N : ℕ) (E : Finset (Finset V)) (X : Finset V) : Prop :=
  CandK N E X ∧ ∀ Y, CandK N E Y → Y.card ≤ X.card

def Cl2K (N : ℕ) (E : Finset (Finset V)) (X : Finset V) : Prop :=
  Cl1K N E X ∧ ∀ Y, Cl1K N E Y → hcountK N E Y ≤ hcountK N E X

def Cl3K (N : ℕ) (E : Finset (Finset V)) (X : Finset V) : Prop :=
  Cl2K N E X ∧ ∀ Y, Cl2K N E Y → (Active E X).card ≤ (Active E Y).card
theorem exists_cl3K (hM : Limit (N+1) E) : ∃ X, Cl3K N E X := by
  have h1 : ∃ X, Cl1K N E X :=
    exists_max_of (P := CandK N E) card (verts E) (fun X h => h.1) (exists_candK hM)
  have h2 : ∃ X, Cl2K N E X :=
    exists_max_of (P := Cl1K N E) (hcountK N E) (verts E) (fun X h => h.1.1) h1
  exact exists_min_of (P := Cl2K N E) (fun X => (Active E X).card) (verts E)
    (fun X h => h.1.1.1) h2

theorem trade_cl2K (hM : Limit (N+1) E) {X e : Finset V} {v w : V} (hX : Cl2K N E X)
    (hr : Rem (inside E (verts E \ X)) N v) (hd : hdeg (inside E (verts E \ X)) v = (N+1))
    (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v) :
    Top (N+1) E w ∧ Cl2K N E (insert v (X.erase w)) := by
  have hsub := hX.1.1.1
  have hind := hX.1.1.2.1
  have hvD := rem_memK hM hsub hind hr
  have hvH : Top (N+1) E v := ⟨rem_liftK hind hr, (trade_edgeK hM hind hr hd).1⟩
  obtain ⟨hc, hcard⟩ := trade_candK hM hsub hind hr hvD hs hoth hw hwv
  have hwX : w ∈ X := hs (mem_erase.mpr ⟨hwv, hw⟩)
  have hvX : v ∉ X := (mem_sdiff.mp hvD).2
  have hc1 : Cl1K N E (insert v (X.erase w)) :=
    ⟨hc, fun Y hY => by rw [hcard]; exact hX.1.2 Y hY⟩
  have hwH : Top (N+1) E w := by
    by_contra hn
    have h1 := hcount_swap_ltK (X := X) hvX hvH hn
    have h2 := hX.2 _ hc1
    omega
  exact ⟨hwH, hc1, fun Y hY => by rw [hcount_swap_eqK hvX hwX hvH hwH]; exact hX.2 Y hY⟩

theorem trade_cl3K (hM : Limit (N+1) E) {X e : Finset V} {v w : V} (hX : Cl3K N E X)
    (hr : Rem (inside E (verts E \ X)) N v) (hd : hdeg (inside E (verts E \ X)) v = (N+1))
    (he : e ∈ E) (hv : v ∈ e) (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v) :
    Cl3K N E (insert v (X.erase w)) ∧ Active E (insert v (X.erase w)) = Active E X := by
  have hsub := hX.1.1.1.1
  have hind := hX.1.1.1.2.1
  have hvD := rem_memK hM hsub hind hr
  have hc2 := (trade_cl2K hM hX.1 hr hd hs hoth hw hwv).2
  have hsubA := BK9.Branch.trade_active hind hvD he hv hs hoth hw hwv
  have heq := eq_of_subset_of_card_le hsubA (hX.2 _ hc2)
  exact ⟨⟨hc2, fun Y hY => by rw [heq]; exact hX.2 Y hY⟩, heq⟩

structure Side (N : ℕ) (F E : Finset (Finset V)) (W : Finset V → ℕ) (X : Finset V) : Prop where
  high : ∀ v, Top N F v → Top (N+1) E v
  exactAdj : ∀ x y, Top N F x → Top N F y → (OAdj F x y ↔ OAdj E x y)
  away : ∀ v, Top N F v → v ∉ X
  extra : ∀ w ∈ X, Top (N+1) E w
  indep : ∀ x ∈ X, ∀ y ∈ X, ¬ OAdj E x y
  swap : ∀ v, Top N F v → ∀ w ∈ X, OAdj E v w →
    W (insert v (X.erase w)) ≤ W X ∧ ∀ u ∈ X, OAdj E v u → u = w
  cover : ∀ x y, Top N F x → Top N F y → OAdj F x y →
    (∃ w ∈ X, OAdj E x w) ∨ (∃ w ∈ X, OAdj E y w)

open Classical in
noncomputable def upper (N : ℕ) (E : Finset (Finset V)) (X : Finset V) :=
  X.filter (Top N E)

theorem choose_side (hM : Limit (N+1) E) (W : Finset V → ℕ) :
    ∃ X, CandK N E X ∧ Side N (inside E (verts E \ X)) E W (upper (N+1) E X) := by
  classical
  obtain ⟨Y,hY⟩ := exists_cl3K hM
  let P := Stars.priority E Y (fun _ => False)
  obtain ⟨Z,⟨hz,ze⟩,mz⟩ :=
    exists_max_of (P := fun X => Cl3K N E X ∧ Active E X = Active E Y)
      (fun X => (X ∩ P).card) (verts E)
      (fun X h => h.1.1.1.1.1) ⟨Y,hY,rfl⟩
  obtain ⟨X,⟨hX,xe,eq⟩,mx⟩ :=
    exists_max_of (P := fun X => Cl3K N E X ∧ Active E X = Active E Y ∧
      (X ∩ P).card = (Z ∩ P).card)
      (fun X => W (upper (N+1) E X)) (verts E)
      (fun X h => h.1.1.1.1.1) ⟨Z,hz,ze,rfl⟩
  have hsub := hX.1.1.1.1
  have hind := hX.1.1.1.2.1
  let F := inside E (verts E \ X)
  let U := upper (N+1) E X
  have high (v) (h : Top N F v) : Top (N+1) E v :=
    ⟨rem_liftK hind h.1,(trade_edgeK hM hind h.1 h.2).1⟩
  have out (v) (h : Top N F v) : v ∈ verts E \ X := rem_memK hM hsub hind h.1
  have up (w) (h : w ∈ U) : w ∈ X := (mem_filter.mp h).1
  have old (x y) (a : Top N F x) (b : Top N F y) : OAdj F x y ↔ OAdj E x y := by
    exact ⟨fun e => ⟨e.1,(mem_inside.mp e.2).1⟩,
      fun e => ⟨e.1,mem_inside.mpr ⟨e.2,insert_subset (out _ a) (singleton_subset_iff.mpr (out _ b))⟩⟩⟩
  have stuck (v) (h : Top N F v) (no : ¬ ∃ w ∈ U, OAdj E v w) : v ∈ Y := by
    obtain ⟨-,e,he,hv,hs,ho⟩ := trade_edgeK hM hind h.1 h.2
    obtain ⟨w,hw,ne⟩ : ∃ w, w ∈ e ∧ w ≠ v := ⟨_,pick_spec (hM.wellFormed e he) hv⟩
    obtain ⟨cl,ac⟩ := trade_cl3K hM hX h.1 h.2 he hv hs ho hw ne
    have best := (mz _ ⟨cl,ac.trans xe⟩).trans_eq eq.symm
    apply Stars.priority_exchange (out _ h) he hv hs ho hw ne xe ac best
    intro adj
    exact (no ⟨w,mem_filter.mpr ⟨hs (mem_erase.mpr ⟨ne,hw⟩),
      (trade_cl2K hM hX.1 h.1 h.2 hs ho hw ne).1⟩,adj⟩).elim
  refine ⟨X,hX.1.1.1,high,old,fun v h i => (mem_sdiff.mp (out _ h)).2 (up _ i),
    fun _ m => (mem_filter.mp m).2,
    fun _ i _ j a => hind _ a.2 (insert_subset (up _ i) (singleton_subset_iff.mpr (up _ j))),?_,?_⟩
  · intro v hv w hw vw
    obtain ⟨-,e,he,i,hs,ho⟩ := trade_edgeK hM hind hv.1 hv.2
    have only (u) (m : u ∈ U) (a : OAdj E v u) : ({v,u} : Finset V) = e := by
      by_contra ne
      exact (mem_sdiff.mp (ho _ a.2 (mem_insert_self ..) ne (mem_insert_of_mem (mem_singleton_self _)))).2 (up _ m)
    have ew := only _ hw vw
    have j : w ∈ e := by rw [← ew]; simp
    have ne := vw.1.symm
    obtain ⟨cl,ac⟩ := trade_cl3K hM hX hv.1 hv.2 he i hs ho j ne
    refine ⟨?_,fun u m a => b2_pair_inj a.1.symm ((only _ m a).trans ew.symm)⟩
    have wp : w ∉ P := by
      intro r
      have a : ∃ f ∈ Active E Y, w ∈ f := by
        by_contra n
        simp [P,Stars.priority,n] at r
      obtain ⟨f,m,fw⟩ := a
      rw [← xe] at m
      obtain ⟨mf,size,len⟩ := mem_filter.mp m
      have neq : f ≠ e := by
        intro h
        rw [h,← ew,card_pair vw.1] at size
        omega
      have vf : v ∉ f := fun x => (mem_sdiff.mp (ho f mf x neq fw)).2 (up _ hw)
      have fy : f ∈ Active E (insert v (X.erase w)) := ac.symm ▸ m
      have le := card_le_one.mp (mem_filter.mp fy).2.2.le
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (f ∩ (verts E \ X)).card by omega)
      obtain ⟨uf,ud⟩ := mem_inter.mp hu
      have uw : u = w := le _
        (mem_inter.mpr ⟨uf,mem_sdiff.mpr ⟨(mem_sdiff.mp ud).1,fun m =>
          (mem_sdiff.mp ud).2 (mem_erase.mp ((mem_insert.mp m).resolve_left
            (fun e => vf (e ▸ uf)))).2⟩⟩) _
        (mem_inter.mpr ⟨fw,mem_sdiff.mpr ⟨subset_verts mf fw,by simp [ne]⟩⟩)
      exact (mem_sdiff.mp ud).2 (uw.symm ▸ up _ hw)
    have same : (insert v (X.erase w) ∩ P).card = (Z ∩ P).card := by
      apply le_antisymm (mz _ ⟨cl,ac.trans xe⟩)
      rw [← eq]
      apply card_le_card
      intro u m
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr
        ⟨fun e => wp (e ▸ (mem_inter.mp m).2),(mem_inter.mp m).1⟩),(mem_inter.mp m).2⟩
    have best := mx _ ⟨cl,ac.trans xe,same⟩
    simpa only [upper,filter_insert,ite_eq_left (high _ hv),filter_erase] using best
  · intro x y a b edge
    by_contra! n
    exact hY.1.1.1.2.1 _ ((old _ _ a b).mp edge).2
      (insert_subset (stuck _ a (by simpa using n.1)) (singleton_subset_iff.mpr (stuck _ b (by simpa using n.2))))
theorem Side.lift {W : Finset V → ℕ} {X : Finset V} (s : Side N F G W X) (i : Below (N+1) G E) : Side N F E W X := by
  have high v h := i.hi v (s.high v h)
  have extra w m := i.hi w (s.extra w m)
  have cut (v) (h : Top N F v) (u) (m : u ∈ X) : OAdj G v u ↔ OAdj E v u :=
    i.old _ _ (s.high _ h) (s.extra _ m)
  refine ⟨high,fun _ _ a b => (s.exactAdj _ _ a b).trans (i.old _ _ (s.high _ a) (s.high _ b)),
    s.away,extra,fun _ a _ b e => s.indep _ a _ b ((i.old _ _ (s.extra _ a) (s.extra _ b)).mpr e),?_,?_⟩
  · intro v h w m a
    obtain ⟨d,u⟩ := s.swap v h w m ((cut v h w m).mpr a)
    exact ⟨d,fun _ t b => u _ t ((cut _ h _ t).mpr b)⟩
  · intro v w a b e
    rcases s.cover v w a b e with ⟨u,m,t⟩ | ⟨u,m,t⟩
    · exact Or.inl ⟨u,m,(cut _ a _ m).mp t⟩
    · exact Or.inr ⟨u,m,(cut _ b _ m).mp t⟩

def Open (N : ℕ) (E : Finset (Finset V)) : Prop :=
  ¬ ∃ Q, Q.card = N ∧ OClique E Q ∧ ∀ u ∈ Q, Rem E N u

theorem minimal (hM : Inputs N E) (bad : ¬ Big N E) :
    ∃ G, Below N G E ∧ Inputs N G ∧ ¬ Big N G ∧ Open N G := by
  induction E using (measure fun F : Finset (Finset V) => (verts F).card).wf.induction with
  | h E ih =>
    by_cases m : Smaller N E
    · refine ⟨E,Below.refl E N,hM,bad,?_⟩
      rintro ⟨Q,n,k,r⟩
      exact bad (reductionK hM m n k r)
    unfold Smaller at m
    push Not at m
    obtain ⟨F,lt,l,b,nb⟩ := m
    obtain ⟨G,j,g,a,o⟩ := ih F lt ⟨l,b.small hM.small⟩ nb
    exact ⟨G,j.trans b,g,a,o⟩

theorem cut_limit (hM : Limit (N+1) E) (hN : 5 ≤ N) {X : Finset V} (hX : CandK N E X) :
    Limit N (inside E (verts E \ X)) := by
  refine ⟨hN,hM.wellFormed.mono (inside_subset _ _),ncol_sideK hM hX.1 hX.2.1,hX.2.2,?_⟩
  intro v hr
  exact Nat.le_of_succ_le_succ ((hdeg_side_succK hM hX.2.1 hr).trans
    (hM.bound v (rem_liftK hX.2.1 hr)))

theorem cut_free (hM : Inputs (N+1) E) (hN : 5 ≤ N) {X : Finset V} (hX : CandK N E X)
    (o : Open (N+1) E) : ¬ Big N (inside E (verts E \ X)) := by
  let L := inside E (verts E \ X)
  have h := cut_limit hM.toLimit hN hX
  have thin (Q) (k : OClique L Q) (r : ∀ v ∈ Q, Top N L v) : Q.card < N := by
    have le := hM.small Q (fun _ a _ b ne => (mem_inside.mp (k _ a _ b ne)).1)
      (fun _ a => ⟨rem_liftK hX.2.1 (r _ a).1,(trade_edgeK hM.toLimit hX.2.1 (r _ a).1 (r _ a).2).1⟩)
    omega
  rintro ⟨Q,n,k⟩
  obtain ⟨d,hd⟩ := h.removable
  have dq : d ∈ Q := by
    by_contra nd
    obtain ⟨c,lt,ok⟩ := hd
    have inj : Set.InjOn c (Q : Set V) := by
      intro u hu v hv e
      by_contra hne
      exact pair_col ok (k u hu v hv hne) (fun h => nd (h ▸ hu)) (fun h => nd (h ▸ hv)) e
    have le := card_le_card_of_injOn c (fun u _ => mem_range.mpr (lt u)) inj
    rw [card_range, n] at le
    omega
  exact o ⟨Q,n,fun u hu v hv ne => (mem_inside.mp (k u hu v hv ne)).1,
    fun u hu => rem_liftK hX.2.1 (all_rem h thin n k dq hd u hu)⟩

theorem descent (hM : Inputs (N+1) E) (hN : 5 ≤ N) (bad : ¬ Big (N+1) E)
    (W : Finset V → ℕ) :
    ∃ F X, Limit N F ∧ ¬ Big N F ∧ Side N F E W X := by
  obtain ⟨G,i,g,_,o⟩ := minimal hM bad
  obtain ⟨X,x,s⟩ := choose_side g.toLimit W
  exact ⟨_,_,cut_limit g.toLimit hN x,cut_free g hN x o,s.lift i⟩
def Rich (N : ℕ) (E : Finset (Finset V)) (v : V) : Prop :=
  Top N E v ∧ ∃ S : Finset V, N ≤ S.card + 3 ∧ ∀ w ∈ S, Top N E w ∧ OAdj E v w

def Contact (N : ℕ) (E : Finset (Finset V)) : Prop :=
  ∃ x y, Rich N E x ∧ Rich N E y ∧ OAdj E x y

theorem contact_of_large (h : Limit N E) (m : ¬ Small N E) : Contact N E := by
  unfold Small at m
  push Not at m
  obtain ⟨Q,k,r,n⟩ := m
  have le := h.size
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < Q.card by omega)
  have rich v (i : v ∈ Q) : Rich N E v := by
    refine ⟨r v i,Q.erase v,by rw [card_erase_of_mem i]; omega,?_⟩
    intro u hu
    obtain ⟨uv,uq⟩ := mem_erase.mp hu
    exact ⟨r _ uq,uv.symm,k v i u uq uv.symm⟩
  exact ⟨x,y,rich _ hx,rich _ hy,ne,k _ hx _ hy ne⟩

theorem contact_five (h : Limit 5 E) (b : ¬ Big 5 E) : Contact 5 E := by
  by_contra no
  have rich v (p : Stars.Hub E v) : Rich 5 E v := by
    obtain ⟨r,a,b,i,j,x,y,ne⟩ := p
    refine ⟨r,{a,b},by rw [card_pair ne],?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl|e
    · exact ⟨i,x⟩
    · rw [mem_singleton.mp e]
      exact ⟨j,y⟩
  apply b
  exact Stars.five ⟨⟨h.wellFormed,h.failure,h.removable,h.bound⟩,
    fun a c e => no ⟨_,_,rich _ a,rich _ c,e⟩⟩

def weight (p : V → ℕ) (X : Finset V) := ∑ v ∈ X, p v

theorem Side.order {X : Finset V} {p : V → ℕ} (s : Side N F E (weight p) X)
    {v w} (h : Top N F v) (m : w ∈ X) (a : OAdj E v w) : p v ≤ p w := by
  have le := (s.swap v h w m a).1
  unfold weight at le
  rw [sum_insert (fun i => s.away v h (mem_erase.mp i).2)] at le
  have := add_sum_erase X p m
  omega

theorem Side.rich {X : Finset V} {W : Finset V → ℕ} (s : Side N F E W X)
    {v w} (h : Rich N F v) (m : w ∈ X) (a : OAdj E v w) : Rich (N+1) E v := by
  obtain ⟨r,S,n,u⟩ := h
  have ws : w ∉ S := fun i => s.away _ (u _ i).1 m
  refine ⟨s.high _ r,insert w S,by rw [card_insert_of_notMem ws]; omega,?_⟩
  intro t ht
  rcases mem_insert.mp ht with rfl|i
  · exact ⟨s.extra _ m,a⟩
  · exact ⟨s.high _ (u _ i).1,(s.exactAdj _ _ r (u _ i).1).mp (u _ i).2⟩

theorem contact (h : Limit N E) (b : ¬ Big N E) : Contact N E := by
  classical
  induction N generalizing E with
  | zero => have := h.size; omega
  | succ n ih =>
    have size := h.size
    by_cases low : n+1 = 5
    · rw [low] at h b ⊢
      exact contact_five h b
    by_cases sm : Small (n+1) E
    · let p := fun v => if Rich (n+1) E v then 1 else 0
      obtain ⟨F,X,f,bf,s⟩ := descent ⟨h,sm⟩ (by omega) b (weight p)
      have up (v) (a : Rich n F v) (t : ∃ w ∈ X, OAdj E v w) : Contact (n+1) E := by
        obtain ⟨w,m,r⟩ := t
        have l := s.order a.1 m r
        have k := s.rich a m r
        refine ⟨v,w,k,?_,r⟩
        by_contra no
        simp [p,k,no] at l
      obtain ⟨x,y,a,c,e⟩ := ih f bf
      exact (s.cover _ _ a.1 c.1 e).elim (up _ a) (up _ c)
    exact contact_of_large h sm

theorem ladder (h : Limit N E) (no : ¬ Contact N E) : Big N E :=
  by_contra (fun b => no (contact h b))

end V5.B.Ladder

end
