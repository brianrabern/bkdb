import Branch.Bridge

/-! Adapted from lean-a021/Hyper/CliqueSetup and Tails. A five-set in
which the three lows are universal allows a missing edge at the two highs. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem rem_deg (hM : Hyp E) {u : V} (hr : Rem E 5 u) : hdeg E u = 5 ∨ hdeg E u = 6 := by
  have h1 := le_hdeg_of_rem hM.wf hM.ncol hr
  have h2 := hM.deg6 u hr
  omega

/-- Five-set, or the larger clique in an induction step. -/
structure Patch (E : Finset (Finset V)) (Q : Finset V) : Prop where
  few : (Q.filter fun u => hdeg E u = 6).card ≤ 2
  full : ∀ u ∈ Q, hdeg E u = 5 → ∀ v ∈ Q, u ≠ v → ({u,v} : Finset V) ∈ E

theorem Hyp.patch (hM : Hyp E) {Q : Finset V} (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) (sz : 4 ≤ Q.card) : Patch E Q := by
  refine ⟨?_,fun u hu _ => hQ u hu⟩
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp h
  simp only [mem_filter] at ha hb hc
  obtain ⟨w,hw,ne⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,b,c}) (t := Q) (lt_of_le_of_lt card_le_three sz)
  simp only [mem_insert,mem_singleton,not_or] at ne
  have ed (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) (n : x ≠ y) : OAdj E x y :=
    ⟨n,hQ x hx y hy n⟩
  exact hM.chain.fan (x := a) (y := b) (z := c) (w := w) ⟨hQr a ha.1,ha.2⟩
    ⟨hQr b hb.1,hb.2⟩ ⟨hQr c hc.1,hc.2⟩ (ed _ ha.1 _ hb.1 ab) (ed _ ha.1 _ hc.1 ac)
    (ed _ hb.1 _ hc.1 bc) (ed _ hw _ ha.1 ne.1) (ed _ hw _ hb.1 ne.2.1) (ed _ hw _ hc.1 ne.2.2)

/-- Three vertices of the clique include one of degree five. -/
theorem clique_low_of_card (hM : Hyp E) {Q : Finset V} (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {K' : Finset V} (hK : K' ⊆ Q) (h3 : 3 ≤ K'.card) :
    ∃ u ∈ K', hdeg E u = 5 := by
  by_contra hno
  have hsub : K' ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    refine mem_filter.mpr ⟨hK hu, (rem_deg hM (hQr u (hK hu))).resolve_left fun h5 => ?_⟩
    exact hno ⟨u, hu, h5⟩
  have h1 := card_le_card hsub
  have h2 := hQ.few
  omega

/-- `Q` has at least three vertices of degree five. -/
theorem clique_three_low (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : 3 ≤ (Q.filter fun u => hdeg E u = 5).card := by
  have h1 := hQ.few
  have h2 : (Q.filter fun u => ¬ hdeg E u = 5) ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨huQ, (rem_deg hM (hQr u huQ)).resolve_left hu5⟩
  have h3 := card_le_card h2
  have h4 := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = 5)
  omega


theorem rest_card {Q : Finset V} {u : V} (hu : u ∈ Q)
    (full : ∀ v ∈ Q, u ≠ v → ({u,v} : Finset V) ∈ E) :
    (qrest E Q u).card + Q.card = hdeg E u + 1 := by
  have hsub : qpairs Q u ⊆ E.filter fun e => u ∈ e := by
    intro g hg
    obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp hg
    exact mem_filter.mpr ⟨full u' hu' hne.symm, by simp⟩
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 := qpairs_card (Q := Q) hu
  unfold qrest hdeg
  omega

theorem patch_blocked (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E)
    (c : V → ℕ) {u : V} (hu : u ∈ Q) :
    2 ≤ (range 5 \ blockedAt E₁ Q c u).card ∧
      (hdeg E u = 5 → 4 ≤ (range 5 \ blockedAt E₁ Q c u).card) := by
  have hsub : blockedAt E₁ Q c u ⊆ range 5 := fun d hd => mem_range.mpr (mem_blockedAt.mp hd).1
  have l := card_sdiff_add_card_eq_card hsub
  rw [card_range] at l
  have bound (S : Finset V) (s : S ⊆ Q) (m : u ∈ S)
      (full : ∀ v ∈ S, u ≠ v → ({u,v} : Finset V) ∈ E) :
      (blockedAt E₁ Q c u).card + S.card ≤ hdeg E u + 1 := by
    have hsub : blockedAt E₁ Q c u ⊆
        ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)) := by
      intro d hd
      obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAt.mp hd
      obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) (mem_of_inter_eq heQ)
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, heQ⟩, hall _ hp1 hp2⟩
    have hsub2 : (E₁.filter fun e => e ∩ Q = {u}) ⊆ qrest E S u := by
      intro e he
      obtain ⟨he, heQ⟩ := mem_filter.mp he
      refine mem_qrest_of_inter (h₁ he) ?_
      have t : e ∩ S ⊆ e ∩ Q := inter_subset_inter Subset.rfl s
      rw [heQ] at t
      exact Subset.antisymm t (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_inter_eq heQ,m⟩))
    have h1 := card_le_card hsub
    have h2 : ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)).card
        ≤ (E₁.filter fun e => e ∩ Q = {u}).card := card_image_le
    have h3 := card_le_card hsub2
    have h4 := rest_card m full
    omega
  by_cases d : hdeg E u = 5
  · have := bound Q Subset.rfl hu (hQ.full u hu d)
    omega
  let A := Q.filter fun v => hdeg E v = 5
  have sz : 3 ≤ A.card := clique_three_low hM hQc hQ hQr
  have n : u ∉ A := by simp [A,d]
  have k := bound (insert u A) (insert_subset hu (filter_subset ..)) (mem_insert_self ..) (by
    intro v hv ne
    obtain ⟨a,b⟩ := mem_filter.mp ((mem_insert.mp hv).resolve_left ne.symm)
    rw [pair_comm]
    exact hQ.full v a b u hu ne.symm)
  rw [card_insert_of_notMem n] at k
  have := hM.deg6 u (hQr u hu)
  omega

/-! ### Extension over the clique -/

/-- **Extension over the clique.**  Let `E₁ ⊆ E` and let `c` be a 5-colouring of the edges of
`E₁` that avoid `Q`.  If no colour is blocked at every vertex of `Q`, then `E₁` is 5-colourable. -/
theorem clique_extend (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) {c : V → ℕ}
    (hc1 : ∀ v, c v < 5) (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b)
    (hno : ¬ ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d) :
    HCol E₁ 5 := by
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
      · by_cases h3 : K'.card ≤ 2
        · have := hone u hu
          have := (patch_blocked hM hQc hQ hQr h₁ c (hK hu)).1
          have := hM.deg6 u (hQr u (hK hu))
          omega
        · obtain ⟨w, hw, hw5⟩ := clique_low_of_card hM hQ hQr hK (by omega)
          have := hone w hw
          have := (patch_blocked hM hQc hQ hQr h₁ c (hK hw)).2 hw5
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
theorem clique_blocked (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  by_contra hno
  exact hM.ncol (clique_extend hM hQc hQ hQr (Subset.refl E) hc1 hc2 hno)

/-- A 5-colouring of the edges avoiding `Q` exists. -/
theorem clique_exists_col (_hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5)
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
theorem clique_low_edge (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {u : V} (hu : u ∈ Q) (hlow : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  have hcard := rest_card hu (hQ.full u hu hlow)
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
theorem tails_rem (hM : Hyp E) {Q : Finset V} (hQr : ∀ u ∈ Q, Rem E 5 u) {s : V}
    (hs : s ∈ tails E Q) : Rem E 5 s := by
  obtain ⟨u, hu, h5, e, he, hQ, hse, hsu⟩ := mem_tails.mp hs
  exact rem_of_edge hM.wf hM.ncol (hQr u hu) h5.le he (mem_of_inter_eq hQ) hse hsu

/-- An edge meeting `Q` only in the low vertex `u` is the edge of `clique_low_edge`. -/
theorem tails_of_low (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {u : V} (hu : u ∈ Q) (h5 : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ (e.erase u).Nonempty ∧ e.erase u ⊆ tails E Q ∧
      (∀ g ∈ E, g ∩ Q = {u} → g = e) ∧
      ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  obtain ⟨e, he, heQ, huniq⟩ := clique_low_edge hM hQc hQ hQr hu h5
  have hue := mem_of_inter_eq heQ
  refine ⟨e, he, heQ, ?_, ?_, ?_, huniq⟩
  · rw [← card_pos, card_erase_of_mem hue]
    have := hM.wf e he
    omega
  · intro s hs
    exact mem_tails.mpr ⟨u, hu, h5, e, he, heQ, (mem_erase.mp hs).2, (mem_erase.mp hs).1⟩
  · intro g hg hgQ
    rcases huniq g hg (mem_of_inter_eq hgQ) with h | ⟨u', hu', hne, rfl⟩
    · exact h
    · exfalso
      have : u' ∈ ({u, u'} : Finset V) ∩ Q := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgQ, mem_singleton] at this
      exact hne this

theorem tails_nonempty (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : (tails E Q).Nonempty := by
  have h3 := clique_three_low hM hQc hQ hQr
  obtain ⟨u, hu⟩ : (Q.filter fun u => hdeg E u = 5).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨huQ, h5⟩ := mem_filter.mp hu
  obtain ⟨e, -, -, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_low hM hQc hQ hQr huQ h5
  exact ⟨s, hsub hs⟩

/-- In every 5-colouring of the edges avoiding `Q`, the tails have one colour, which is blocked
at every vertex of `Q`. -/
theorem tails_mono (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ (∀ s ∈ tails E Q, c s = d) ∧
      ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  obtain ⟨d, hd, hall⟩ := clique_blocked hM hQc hQ hQr hc1 hc2
  refine ⟨d, hd, fun s hs => ?_, hall⟩
  obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tails.mp hs
  obtain ⟨e', he', he'Q, hcol⟩ := hall u hu
  obtain ⟨e₀, -, -, -, -, key, -⟩ := tails_of_low hM hQc hQ hQr hu h5
  have h1 := key e he heQ
  have h2 := key e' he' he'Q
  rw [h1] at hse
  rw [h2] at hcol
  exact hcol s hse hsu

end BK9.Branch
