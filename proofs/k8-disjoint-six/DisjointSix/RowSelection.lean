import DisjointSix.Contacts

/-! ## MoonInner.Many -/

section
/- Adapted from Hyper.CliqueMany. -/
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {R : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)}

def Smaller (E : Finset (Finset V)) (R : Finset V) (N : V → Finset V) : Prop :=
  ∀ D : Finset (Finset V), (verts D).card < (verts E).card → Input D R N → HasK6 D

theorem few_of_lift (hM : Input E R N) {D : Finset (Finset V)}
    (h : ∀ v, Hot D R N v → Hot E R N v) : (exceptions D R N).card ≤ 1 := by
  classical
  refine (card_le_card ?_).trans hM.few
  intro v hv
  exact mem_filter.mpr ⟨(mem_filter.mp hv).1,h _ (mem_filter.mp hv).2⟩

theorem restore_bound (hM : Input E R N) {D : Finset (Finset V)}
    (wf : WF D) (fail : ¬ Sol D R N 5) (ex : ∃ v, Can D R N 5 v)
    (lift : ∀ v, Can D R N 5 v → Can E R N 5 v)
    (mon : ∀ v, hdeg D v ≤ hdeg E v)
    (edge : ∀ a b, Hot D R N a → Hot D R N b → OAdj D a b → OAdj E a b) :
    Input D R N := by
  have nd (v : V) : deg D R N v ≤ deg E R N v := Nat.add_le_add_right (mon v) _
  have hh : ∀ v, Hot D R N v → Hot E R N v := by
    rintro v ⟨hv,hd⟩
    exact ⟨lift _ hv,le_antisymm (hM.degree _ (lift _ hv)) (hd ▸ nd v)⟩
  refine ⟨⟨hM.rows,wf,fail,ex,fun v hv => (nd v).trans (hM.degree _ (lift _ hv)),?_⟩,
    hM.size,few_of_lift hM hh⟩
  intro v a b hv hd ha da hb db va vb
  have V' := hh _ ⟨hv,hd⟩
  have A := hh _ ⟨ha,da⟩
  have B := hh _ ⟨hb,db⟩
  exact hM.matching _ _ _ V'.1 V'.2 A.1 A.2 B.1 B.2
    (edge _ _ ⟨hv,hd⟩ ⟨ha,da⟩ va) (edge _ _ ⟨hv,hd⟩ ⟨hb,db⟩ vb)

theorem b1_wf (hM : Input E R N) {Q : Finset V} (h2 : 2 ≤ (tails E Q).card) : WF (b1_J E Q) := by
  intro e he
  rcases b1_mem_J.mp he with rfl | ⟨he, -⟩
  · exact h2
  · exact hM.wf e he

theorem b1_ncol (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) : ¬ Sol (b1_J E Q) R N 5 := by
  rintro ⟨c, hc1, hc2, hf⟩
  obtain ⟨d, -, hd, -⟩ := tails_mono hM hQc hQ hQr hc1 hf
    (fun e he hdis => hc2 e (b1_mem_J.mpr (Or.inr ⟨he, hdis⟩)))
  obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (b1_mem_J.mpr (Or.inl rfl))
  exact hab ((hd a ha).trans (hd b hb).symm)

theorem b1_rem_tail (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5)
    (hQr : ∀ u ∈ Q, Clear E R N u) {s : V} (hs : s ∈ tails E Q) : Can (b1_J E Q) R N 5 s := by
  obtain ⟨c, hc1, hf, hc2⟩ := clique_exists_col hM hQc hQr
  refine ⟨c, hc1, fun e he => ?_,Fit.drop hf s⟩
  obtain ⟨heJ, hse⟩ := mem_del.mp he
  rcases b1_mem_J.mp heJ with rfl | ⟨he, hdis⟩
  · exact absurd hs hse
  · exact hc2 e he hdis

/-! ### Step 4: lifting -/

/-- A vertex removable in `J` is removable in `E`. -/
theorem b1_lift (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) {w : V} (hw : Can (b1_J E Q) R N 5 w) : Can E R N 5 w := by
  obtain ⟨c, hc1, hc2, hf⟩ := hw
  refine clique_extend hM hQc hQ hQr (E₁ := del E w) (fun e he => (mem_del.mp he).1) hc1 ?_ (fun _ _ => erase_subset _ _) hf ?_
  · intro e he hdis
    obtain ⟨heE, hwe⟩ := mem_del.mp he
    exact hc2 e (mem_del.mpr ⟨b1_mem_J.mpr (Or.inr ⟨heE, hdis⟩), hwe⟩)
  · rintro ⟨d, -, hd⟩
    have key : ∀ s ∈ tails E Q, c s = d ∧ s ≠ w := by
      intro s hs
      obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tails.mp hs
      obtain ⟨e', he', he'Q, hcol⟩ := hd u hu
      obtain ⟨he'E, hwe'⟩ := mem_del.mp he'
      obtain ⟨e₀, -, -, -, -, uniq, -⟩ := tails_of_low hM hQc hQ hQr hu h5
      have h1 : e = e₀ := uniq e he heQ
      have h2 : e' = e₀ := uniq e' he'E he'Q
      have hse' : s ∈ e' := by
        rw [h2, ← h1]
        exact hse
      exact ⟨hcol s hse' hsu, fun h : s = w => hwe' (h ▸ hse')⟩
    have hwS : w ∉ tails E Q := fun h => (key w h).2 rfl
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (mem_del.mpr ⟨b1_mem_J.mpr (Or.inl rfl), hwS⟩)
    exact hab ((key a ha).1.trans (key b hb).1.symm)
theorem b1_pair_false (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) {p q : V} (hS : tails E Q = {p, q})
    (hp : deg (b1_J E Q) R N p = 6) (hq : deg (b1_J E Q) R N q = 6) : False := by
  have h3 := clique_three_low hM hQc hQ hQr
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    two_lt_card_iff.mp (by omega : 2 < (Q.filter fun u => hdeg E u = 5).card)
  simp only [mem_filter] at ha hb hc
  have hedge : ∀ u ∈ Q, hdeg E u = 5 →
      (∃ e ∈ E, e ∩ Q = {u} ∧ p ∈ e) ∨ (∃ e ∈ E, e ∩ Q = {u} ∧ q ∈ e) := by
    intro u hu h5
    obtain ⟨e, he, heQ, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_low hM hQc hQ hQr hu h5
    have hsS := hsub hs
    rw [hS, mem_insert, mem_singleton] at hsS
    have hse := (mem_erase.mp hs).2
    rcases hsS with h | h
    · exact Or.inl ⟨e, he, heQ, h ▸ hse⟩
    · exact Or.inr ⟨e, he, heQ, h ▸ hse⟩
  have hshare : ∀ x ∈ tails E Q, deg (b1_J E Q) R N x = 6 → ∀ u ∈ Q, ∀ u' ∈ Q, u ≠ u' →
      (∃ e ∈ E, e ∩ Q = {u} ∧ x ∈ e) → (∃ e ∈ E, e ∩ Q = {u'} ∧ x ∈ e) → False := by
    rintro x hx hx6 u hu u' hu' hne ⟨e, he, heQ, hxe⟩ ⟨e', he', heQ', hxe'⟩
    have hee : e ≠ e' := by
      rintro rfl
      rw [heQ] at heQ'
      exact hne (singleton_injective heQ')
    have h1 := b1_hdeg_two (Q := Q) he he' hee hxe hxe'
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ) hu)
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ') hu')
    have h2 := hM.degree x (tails_rem hM hQr hx)
    unfold deg at h2 hx6
    omega
  have hpS : p ∈ tails E Q := by
    rw [hS]
    simp
  have hqS : q ∈ tails E Q := by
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

theorem b1_mhyp (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) (h2 : 2 ≤ (tails E Q).card) : Input (b1_J E Q) R N := by
  refine restore_bound hM (b1_wf hM h2) (b1_ncol hM hQc hQ hQr) ?_
    (fun _ => b1_lift hM hQc hQ hQr) b1_hdeg_le ?_
  · obtain ⟨s,hs⟩ := tails_nonempty hM hQc hQ hQr
    exact ⟨s,b1_rem_tail hM hQc hQr hs⟩
  · intro a b ha hb hadj
    rcases b1_mem_J.mp hadj.2 with he|he
    · exact (b1_pair_false hM hQc hQ hQr he.symm ha.2 hb.2).elim
    exact ⟨hadj.1,he.1⟩

end Moon.InnerProof

end

/-! ## MoonInner.Pair -/

section
/- Adapted from Hyper.CliqueMany. Charge every forbidden row colour once. -/
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {R : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)}

theorem effective_low (hM : Input E R N) {F K : Finset V} (hF : OClique E F)
    (hr : ∀ x ∈ F, Can E R N 5 x) (hs : K ⊆ F) (hk : 3 ≤ K.card) :
    ∃ x ∈ K, deg E R N x ≤ 5 := by
  by_contra! hn
  have hi : ∀ x ∈ K, Hot E R N x := by
    intro x hx
    have hc := hr x (hs hx)
    exact ⟨hc,le_antisymm (hM.degree x hc) (hn x hx)⟩
  obtain ⟨a,b,d,ha,hb,hd,ab,ad,bd⟩ := two_lt_card_iff.mp hk
  exact bd (hM.matching a b d (hi _ ha).1 (hi _ ha).2 (hi _ hb).1 (hi _ hb).2
    (hi _ hd).1 (hi _ hd).2 ⟨ab,hF a (hs ha) b (hs hb) ab⟩ ⟨ad,hF a (hs ha) d (hs hd) ad⟩)

theorem b1_colour (hM : Input E R N) {K : Finset V} (hKc : K.card = 6) {w z : V} (hw : w ∈ K)
    (hz : z ∈ K) (hwz : w ≠ z) (hnE : ({w, z} : Finset V) ∉ E)
    (hpair : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} → ({u, v} : Finset V) ∈ E)
    (hKr : ∀ x ∈ K, Can E R N 5 x) : Sol E R N 5 := by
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
  -- the four other vertices
  obtain ⟨F, hFdef⟩ : ∃ F : Finset V, F = (K.erase w).erase z := ⟨_, rfl⟩
  have hFmem : ∀ x, x ∈ F ↔ x ∈ K ∧ x ≠ w ∧ x ≠ z := by
    intro x
    rw [hFdef, mem_erase, mem_erase]
    tauto
  have hFc : F.card = 4 := by
    rw [hFdef, card_erase_of_mem (mem_erase.mpr ⟨hwz.symm, hz⟩), card_erase_of_mem hw, hKc]
  have hKcase : ∀ x ∈ K, x = w ∨ x = z ∨ x ∈ F := by
    intro x hx
    by_cases h1 : x = w
    · exact Or.inl h1
    · by_cases h2 : x = z
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ((hFmem x).mpr ⟨hx, h1, h2⟩))
  -- the two five-cliques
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
  have hKzc : (K.erase z).card = 5 := by rw [card_erase_of_mem hz, hKc]
  have hKwc : (K.erase w).card = 5 := by rw [card_erase_of_mem hw, hKc]
  have hFcl : OClique E F := by
    intro u hu v hv huv
    obtain ⟨huK, huw, -⟩ := (hFmem u).mp hu
    obtain ⟨hvK, hvw, -⟩ := (hFmem v).mp hv
    exact hKw u (mem_erase.mpr ⟨huw, huK⟩) v (mem_erase.mpr ⟨hvw, hvK⟩) huv
  have hFr : ∀ f ∈ F, Can E R N 5 f := fun f hf => hKr f ((hFmem f).mp hf).1
  have hdw := hM.degree w (hKr w hw)
  have hdz := hM.degree z (hKr z hz)
  obtain ⟨c₀,hc1,hc2,p,hp,hp'⟩ := hKr w hw
  -- the edges through `w` or `z` that avoid `F`
  obtain ⟨X, hXdef⟩ : ∃ X : Finset (Finset V),
      X = E.filter (fun g => (w ∈ g ∨ z ∈ g) ∧ ∀ x ∈ g, x ∈ K → x = w ∨ x = z) := ⟨_, rfl⟩
  have hXmem : ∀ g, g ∈ X ↔ g ∈ E ∧ (w ∈ g ∨ z ∈ g) ∧ ∀ x ∈ g, x ∈ K → x = w ∨ x = z := by
    intro g
    rw [hXdef, mem_filter]
  have hXc : X.card + (ban N p w ∪ ban N p z).card ≤ 4 := by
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
    have := (card_union_le _ _).trans (Nat.add_le_add (ban_bound hM.rows hp w) (ban_bound hM.rows hp z))
    unfold deg at hdw hdz
    omega
  -- each such edge has a member other than `w`, `z`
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
    have hcard := hM.wf g hgE
    have hgeq : g = {w, z} := eq_of_subset_of_card_le hsub (by
      rw [card_pair hwz]
      exact hcard)
    exact hnE (hgeq ▸ hgE)
  have : Nonempty V := ⟨w⟩
  choose! t ht1 ht2 ht3 using ht
  obtain ⟨α,hα,hα'⟩ := exists_mem_notMem_of_card_lt_card
    (show (X.image (fun g => c₀ (t g)) ∪ (ban N p w ∪ ban N p z)).card < (range 5).card by
      rw [card_range]
      exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)) (by omega))
  have hαn : α ∉ X.image (fun g => c₀ (t g)) := fun h => hα' (mem_union_left _ h)
  rw [mem_range] at hα
  -- the lists of the vertices of `F`
  obtain ⟨L, hLdef⟩ : ∃ L : V → Finset ℕ, ∀ f, L f = ((range 5).erase α) \
      (((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g)) ∪ ban N p f) := ⟨_, fun _ => rfl⟩
  have hLc : ∀ f ∈ F, 9 ≤ (L f).card + deg E R N f := by
    intro f hf
    obtain ⟨hfK, hfw, hfz⟩ := (hFmem f).mp hf
    have hsub : qpairs K f ∪ (E.filter fun g => g ∩ K = {f}) ⊆ E.filter fun e => f ∈ e := by
      intro g hg
      rcases mem_union.mp hg with h | h
      · obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp h
        exact mem_filter.mpr ⟨hpair' f hfK u' hu' hne.symm (fun h => hfw h.1)
          (fun h => hfz h.1), by simp⟩
      · obtain ⟨hgE, hgK⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hgE, mem_of_inter_eq hgK⟩
    have hdisj : Disjoint (qpairs K f) (E.filter fun g => g ∩ K = {f}) := by
      rw [disjoint_left]
      intro g hg hg'
      obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp hg
      have hgK := (mem_filter.mp hg').2
      have hmem : u' ∈ ({f, u'} : Finset V) ∩ K := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgK, mem_singleton] at hmem
      exact hne hmem
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at h1
    have h2 := qpairs_card (Q := K) hfK
    have h3 : ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g)).card
        ≤ (E.filter fun g => g ∩ K = {f}).card := card_image_le
    have hit := ban_bound hM.rows hp f
    have h3' := (card_union_le _ _).trans (Nat.add_le_add h3 hit)
    have h4 := le_card_sdiff (((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g)) ∪ ban N p f)
      ((range 5).erase α)
    unfold deg
    rw [card_erase_of_mem (mem_range.mpr hα), card_range] at h4
    have h5 : hdeg E f = (E.filter fun e => f ∈ e).card := rfl
    rw [hLdef f]
    omega
  -- Hall's condition
  have hall : ∀ K' ⊆ F, K'.card ≤ (K'.biUnion L).card := by
    intro K' hK'
    have hle := card_le_card hK'
    rw [hFc] at hle
    have hone : ∀ u ∈ K', (L u).card ≤ (K'.biUnion L).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem L hu)
    rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    · by_cases h3 : K'.card ≤ 3
      · have := hone u hu
        have := hLc u (hK' hu)
        have := hM.degree u (hFr u (hK' hu))
        omega
      · obtain ⟨x, hx, hx5⟩ := effective_low hM hFcl hFr hK' (by omega)
        have := hone x hx
        have := hLc x (hK' hx)
        omega
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ f ∈ F, γ f < 5 ∧ γ f ≠ α ∧ ∀ g ∈ E, g ∩ K = {f} → c₀ (pick f g) ≠ γ f := by
    intro f hf
    have hmem := hγ1 f hf
    rw [hLdef f, mem_sdiff, mem_erase, mem_range] at hmem
    exact ⟨hmem.1.2, hmem.1.1, fun g hg hgK heq =>
      hmem.2 (mem_union_left _ (mem_image.mpr ⟨g, mem_filter.mpr ⟨hg, hgK⟩, heq⟩))⟩
  -- the colouring
  obtain ⟨col, hcol⟩ : ∃ col : V → ℕ, ∀ v, col v =
      if v = w ∨ v = z then α else if v ∈ F then γ v else c₀ v := ⟨_, fun _ => rfl⟩
  have hcw : col w = α := by
    rw [hcol]
    simp
  have hcz : col z = α := by
    rw [hcol]
    simp
  have hcF : ∀ f ∈ F, col f = γ f := by
    intro f hf
    obtain ⟨-, hfw, hfz⟩ := (hFmem f).mp hf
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
  refine ⟨col, fun v => ?_, fun g hg => ?_,p,hp,?_⟩
  · rw [hcol]
    split_ifs with h1 h2
    · exact hα
    · exact (hγ v h2).1
    · exact hc1 v
  · by_cases hf : ∃ f ∈ g, f ∈ F
    · obtain ⟨f, hfg, hfF⟩ := hf
      obtain ⟨hfK, hfw, hfz⟩ := (hFmem f).mp hfF
      by_cases hx : ∃ x ∈ g, x ∈ K ∧ x ≠ f
      · obtain ⟨x, hxg, hxK, hxf⟩ := hx
        refine ⟨x, hxg, f, hfg, ?_⟩
        rw [hcF f hfF]
        rcases hKcase x hxK with h | h | hxF
        · rw [h, hcw]
          exact (hγ f hfF).2.1.symm
        · rw [h, hcz]
          exact (hγ f hfF).2.1.symm
        · rw [hcF x hxF]
          exact fun h => hxf (hγ2 (mem_coe.mpr hxF) (mem_coe.mpr hfF) h)
      · have hgK : g ∩ K = {f} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hxg, hxK⟩
            by_contra hxf
            exact hx ⟨x, hxg, hxK, hxf⟩
          · rintro rfl
            exact ⟨hfg, hfK⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf g hg) hfg
        have hpK : pick f g ∉ K := fun h => hx ⟨_, hp1, h, hp2⟩
        refine ⟨pick f g, hp1, f, hfg, ?_⟩
        rw [hcO _ hpK, hcF f hfF]
        exact (hγ f hfF).2.2 g hg hgK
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
  · intro i x hx he
    have hx' : col x ∈ ban N p x := mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,he.symm⟩
    by_cases hm : x ∈ K
    · rcases hKcase x hm with rfl|rfl|hF
      · rw [hcw] at hx'
        exact hα' (mem_union_right _ (mem_union_left _ hx'))
      · rw [hcz] at hx'
        exact hα' (mem_union_right _ (mem_union_right _ hx'))
      · rw [hcF x hF] at hx'
        have mem := hγ1 x hF
        rw [hLdef] at mem
        exact (mem_sdiff.mp mem).2 (mem_union_right _ hx')
    rw [hcO x hm] at he
    exact hp' i x (mem_erase.mpr ⟨fun hh => hm (hh.symm ▸ hw),hx⟩) he

theorem tails_card_le_one (hM : Input E R N) (hK6 : ¬ HasK6 E) (IH : Smaller E R N) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Clear E R N u) :
    (tails E Q).card ≤ 1 := by
  by_contra hcon
  have h2 : 2 ≤ (tails E Q).card := by omega
  have hMJ := b1_mhyp hM hQc hQ hQr h2
  obtain ⟨K, hKc, hK⟩ := IH (b1_J E Q) (b1_verts_lt hQc hQ) hMJ
  by_cases h : ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧ ({u, v} : Finset V) = tails E Q
  · obtain ⟨w, hw, z, hz, hwz, hS⟩ := h
    have hother : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} →
        ({u, v} : Finset V) ∈ E := by
      intro u hu v hv huv hne
      rcases b1_mem_J.mp (hK u hu v hv huv) with h | h
      · exact absurd (h.trans hS.symm) hne
      · exact h.1
    have hnE : ({w, z} : Finset V) ∉ E := by
      intro hE
      refine hK6 ⟨K, hKc, fun u hu v hv huv => ?_⟩
      by_cases hne : ({u, v} : Finset V) = {w, z}
      · rw [hne]
        exact hE
      · exact hother u hu v hv huv hne
    have hwS : w ∈ tails E Q := by
      rw [← hS]
      simp
    have hKrJ := fill_clique hMJ.wf hMJ.rows hKc hK (k := 5) (by decide) hMJ.degree hMJ.matching (b1_rem_tail hM hQc hQr hwS) hw
    have hKr : ∀ x ∈ K, Can E R N 5 x := fun x hx => b1_lift hM hQc hQ hQr (hKrJ x hx)
    exact hM.fail (b1_colour hM hKc hw hz hwz hnE hother hKr)
  · refine hK6 ⟨K, hKc, fun u hu v hv huv => ?_⟩
    rcases b1_mem_J.mp (hK u hu v hv huv) with h' | h'
    · exact absurd ⟨u, hu, v, hv, huv, h'⟩ h
    · exact h'.1

end Moon.InnerProof

end

/-! ## MoonInner.Single -/

section
/- Adapted from Hyper.CliqueSingle. The sole exterior supplier w
   can have a pin, counted as one of its three external incidences. -/
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {R : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)}

theorem b2_low (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) {w : V} (hS : tails E Q = {w}) {u : V} (hu : u ∈ Q)
    (h5 : hdeg E u = 5) :
    ({u, w} : Finset V) ∈ E ∧ ∀ g ∈ E, g ∩ Q = {u} → g = {u, w} := by
  obtain ⟨e, he, heQ, hne, hsub, huniq, -⟩ := tails_of_low hM hQc hQ hQr hu h5
  rw [hS] at hsub
  have h1 : e.erase u = {w} := (Finset.Nonempty.subset_singleton_iff hne).mp hsub
  have h2 : insert u (e.erase u) = e := insert_erase (mem_of_inter_eq heQ)
  rw [h1] at h2
  refine ⟨?_, fun g hg hgQ => (huniq g hg hgQ).trans h2.symm⟩
  rw [h2]
  exact he
theorem b2_inter_card (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) {a : V} (ha : a ∈ Q) :
    (E.filter fun e => e ∩ Q = {a}).card ≤ 2 := by
  have hsub : (E.filter fun e => e ∩ Q = {a}) ⊆ qrest E Q a := by
    intro e he
    exact mem_qrest_of_inter (mem_filter.mp he).1 (mem_filter.mp he).2
  have h1 := card_le_card hsub
  have h2 := qrest_card hQ ha
  have h3 := (clean_degree hM (hQr a ha)).2
  omega

theorem b2_opts (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) {w : V} (hS : tails E Q = {w}) {a : V} (ha : a ∈ Q)
    (haw : ({a, w} : Finset V) ∉ E) :
    5 ≤ ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card +
      (E.filter fun e => e ∩ Q = {a}).card + (if w ∈ R.biUnion N then 1 else 0) := by
  obtain ⟨c₀, h01, ⟨f,hf,hfit⟩, h02⟩ := clique_exists_col hM hQc hQr
  have hwT : w ∈ tails E Q := by
    rw [hS]
    exact mem_singleton_self w
  have hwQ : w ∉ Q := tails_notMem hwT
  have haw' : a ≠ w := fun h => hwQ (h ▸ ha)
  have hsub : range 5 ⊆
      ((((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image fun g => c₀ (pick w g)) ∪
        ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g))) ∪ ban N f w := by
    intro α hα
    rw [mem_union]
    by_contra hno
    obtain ⟨hno,hn⟩ := not_or.mp hno
    obtain ⟨hbad,hserve⟩ := not_or.mp (mem_union.mpr.mt hno)
    have hα5 : α < 5 := mem_range.mp hα
    have hc1 : ∀ v, Function.update c₀ w α v < 5 := by
      intro x
      by_cases h : x = w
      · subst h
        rw [Function.update_self]
        exact hα5
      · rw [Function.update_of_ne h]
        exact h01 x
    have hc2 : ∀ e ∈ E, Disjoint e Q →
        ∃ x ∈ e, ∃ y ∈ e, Function.update c₀ w α x ≠ Function.update c₀ w α y := by
      intro e he hd
      by_cases hwe : w ∈ e
      · obtain ⟨h1, h2⟩ := pick_spec (hM.wf e he) hwe
        refine ⟨pick w e, h1, w, hwe, ?_⟩
        rw [Function.update_of_ne h2, Function.update_self]
        exact fun h => hbad (mem_image.mpr
          ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨he, hwe⟩, hd⟩, h⟩)
      · obtain ⟨x, hx, y, hy, hxy⟩ := h02 e he hd
        refine ⟨x, hx, y, hy, ?_⟩
        rw [Function.update_of_ne (fun h : x = w => hwe (h ▸ hx)),
          Function.update_of_ne (fun h : y = w => hwe (h ▸ hy))]
        exact hxy
    have ok : Fit R N 5 (Function.update c₀ w α) := by
      refine ⟨f,hf,fun i x hx => ?_⟩
      by_cases h : x = w
      · subst x
        rw [Function.update_self]
        exact fun e => hn (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,e.symm⟩)
      rw [Function.update_of_ne h]
      exact hfit i x hx
    obtain ⟨d, -, hd1, hd2⟩ := tails_mono hM hQc hQ hQr hc1 ok hc2
    have hdα : α = d := by
      rw [← hd1 w hwT, Function.update_self]
    obtain ⟨g, hg, hgQ, hall⟩ := hd2 a ha
    obtain ⟨h1, h2, h3⟩ := b2_pick2_spec hM.wf hg (mem_of_inter_eq hgQ) haw'
      (fun h => haw (h ▸ hg))
    have hcol := hall (b2_pick2 a w g) h1 h2
    rw [Function.update_of_ne h3, ← hdα] at hcol
    exact hserve (mem_image.mpr ⟨g, mem_filter.mpr ⟨hg, hgQ⟩, hcol⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at h1
  have := ban_bound hM.rows hf w
  have h2 := card_union_le
    (((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image fun g => c₀ (pick w g))
    ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g))
  have h3 : (((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image
      fun g => c₀ (pick w g)).card ≤
      ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card := card_image_le
  have h4 : ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g)).card ≤
      (E.filter fun e => e ∩ Q = {a}).card := card_image_le
  omega

/-- What Part B needs about a vertex `a ∈ Q`. -/
structure Cfg (E : Finset (Finset V)) (R : Finset V) (N : V → Finset V) (Q : Finset V) (w a : V) : Prop where
  hM : Input E R N
  hQc : Q.card = 5
  hQ : OClique E Q
  hQr : ∀ u ∈ Q, Clear E R N u
  hwQ : w ∉ Q
  haQ : a ∈ Q
  low : ∃ u ∈ Q, ∀ g ∈ E, g ∩ Q = {u} → g = {u, w}
  high : ∀ g ∈ E, g ∩ Q = {a} → w ∉ g
  Dw3 : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card + (if w ∈ R.biUnion N then 1 else 0) = 3

/-- **Part A.** -/
theorem b2_partA (hM : Input E R N) (hK6 : ¬ HasK6 E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Clear E R N u) {w : V}
    (hS : tails E Q = {w}) :
    Can E R N 5 w ∧ deg E R N w = 6 ∧ ∃ a b, a ≠ b ∧ hdeg E a = 6 ∧ hdeg E b = 6 ∧
      Cfg E R N Q w a ∧ Cfg E R N Q w b := by
  have hwT : w ∈ tails E Q := by
    rw [hS]
    exact mem_singleton_self w
  have hwQ : w ∉ Q := tails_notMem hwT
  have hwr : Can E R N 5 w := tails_rem hM hQr hwT
  have hw6 : (E.filter fun e => w ∈ e).card + (if w ∈ R.biUnion N then 1 else 0) ≤ 6 := hM.degree w hwr
  have h3 := clique_three_low hM hQc hQ hQr
  -- the pairs from the low vertices to `w`
  have hLsub : ((Q.filter fun u => hdeg E u = 5).image fun u => ({u, w} : Finset V)) ⊆
      (E.filter fun e => w ∈ e).filter fun e => ¬ Disjoint e Q := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(b2_low hM hQc hQ hQr hS huQ hu5).1, by simp⟩, ?_⟩
    rw [not_disjoint_iff]
    exact ⟨u, by simp, huQ⟩
  have hLcard : ((Q.filter fun u => hdeg E u = 5).image fun u => ({u, w} : Finset V)).card
      = (Q.filter fun u => hdeg E u = 5).card := by
    apply card_image_of_injOn
    intro u hu u' _ h
    have huQ : u ∈ Q := (mem_filter.mp (mem_coe.mp hu)).1
    have h' : ({w, u} : Finset V) = {w, u'} := by
      rw [pair_comm w u, pair_comm w u']
      exact h
    exact b2_pair_inj (fun h'' : u = w => hwQ (h'' ▸ huQ)) h'
  have hsplit := card_filter_add_card_filter_not (s := E.filter fun e => w ∈ e)
    (fun e => Disjoint e Q)
  -- a vertex of `Q` not joined to `w`
  have hex : ∃ a ∈ Q, ({a, w} : Finset V) ∉ E := by
    by_contra hno
    have hall : ∀ u ∈ Q, ({u, w} : Finset V) ∈ E := by
      intro u hu
      by_contra hn
      exact hno ⟨u, hu, hn⟩
    refine hK6 ⟨insert w Q, ?_, ?_⟩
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
  have hopt := b2_opts hM hQc hQ hQr hS ha₀ ha₀w
  have hG := b2_inter_card hM hQc hQ hQr ha₀
  have h4 := card_le_card hLsub
  rw [hLcard] at h4
  have hDw : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card + (if w ∈ R.biUnion N then 1 else 0) = 3 := by omega
  have hL3 : (Q.filter fun u => hdeg E u = 5).card = 3 := by omega
  have hw6' : deg E R N w = 6 := by
    show (E.filter fun e => w ∈ e).card + (if w ∈ R.biUnion N then 1 else 0) = 6
    omega
  have hMeq := eq_of_subset_of_card_le hLsub (by
    rw [hLcard]
    omega)
  obtain ⟨u₀, hu₀⟩ : (Q.filter fun u => hdeg E u = 5).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨hu₀Q, hu₀5⟩ := mem_filter.mp hu₀
  have hcfg : ∀ h ∈ Q, ¬ hdeg E h = 5 → Cfg E R N Q w h := by
    intro h hh hh5
    refine ⟨hM, hQc, hQ, hQr, hwQ, hh, ⟨u₀, hu₀Q, (b2_low hM hQc hQ hQr hS hu₀Q hu₀5).2⟩,
      ?_, hDw⟩
    intro g hg hgQ hwg
    have hhg := mem_of_inter_eq hgQ
    have hgM : g ∈ (E.filter fun e => w ∈ e).filter fun e => ¬ Disjoint e Q :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hg, hwg⟩, not_disjoint_iff.mpr ⟨h, hhg, hh⟩⟩
    rw [← hMeq] at hgM
    obtain ⟨u', hu', hgeq⟩ := mem_image.mp hgM
    obtain ⟨-, hu'5⟩ := mem_filter.mp hu'
    rw [← hgeq, mem_insert, mem_singleton] at hhg
    rcases hhg with h1 | h1
    · exact hh5 (h1 ▸ hu'5)
    · exact hwQ (h1 ▸ hh)
  have hHc : (Q.filter fun u => ¬ hdeg E u = 5).card = 2 := by
    have := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = 5)
    omega
  obtain ⟨a, b, hab, hH⟩ := card_eq_two.mp hHc
  have haH : a ∈ Q.filter fun u => ¬ hdeg E u = 5 := by
    rw [hH]
    simp
  have hbH : b ∈ Q.filter fun u => ¬ hdeg E u = 5 := by
    rw [hH]
    simp
  obtain ⟨haQ, ha5⟩ := mem_filter.mp haH
  obtain ⟨hbQ, hb5⟩ := mem_filter.mp hbH
  exact ⟨hwr, hw6', a, b, hab, (rem_deg hM (hQr a haQ)).resolve_left ha5,
    (rem_deg hM (hQr b hbQ)).resolve_left hb5, hcfg a haQ ha5, hcfg b hbQ hb5⟩
end Moon.InnerProof

end

/-! ## MoonInner.Merge -/

section
/- Adapted from Hyper.CliqueSingle. The child keeps the vertex w
   for the identified pair, so its row contact needs no relabelling. -/
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {R : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)}

variable {Q : Finset V} {w a : V}
theorem b2_J_disj (cfg : Cfg E R N Q w a) {g : Finset V} (hg : g ∈ b2_J E Q w a) :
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

theorem b2_J_wf (cfg : Cfg E R N Q w a) : WF (b2_J E Q w a) := by
  intro g hg
  rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
  · exact cfg.hM.wf g h.1
  · have hwe := cfg.high e he heQ
    rw [hge, card_insert_of_notMem (fun h => hwe (mem_erase.mp h).2),
      card_erase_of_mem (mem_of_inter_eq heQ)]
    have := cfg.hM.wf e he
    omega

theorem b2_lift (cfg : Cfg E R N Q w a) {X : Finset V} (hwX : w ∉ X) {c : V → ℕ}
    (hc1 : ∀ v, c v < 5)
    {M : V → Finset V} (hm : ∀ i ∈ R, M i ⊆ N i) (hf : Fit R M 5 c)
    (hc2 : ∀ g ∈ b2_J E Q w a, Disjoint g X → ∃ x ∈ g, ∃ y ∈ g, c x ≠ c y) :
    Sol (E.filter fun e => Disjoint e X) R M 5 := by
  refine clique_extend cfg.hM cfg.hQc cfg.hQ cfg.hQr (filter_subset _ _) hc1 ?_ hm hf ?_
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

omit [DecidableEq V] in
theorem sol_sub {D : Finset (Finset V)} (s : Sol E R N 5) (ss : D ⊆ E) : Sol D R N 5 := by
  obtain ⟨c,hc,he,hf⟩ := s
  exact ⟨c,hc,fun e hg => he _ (ss hg),hf⟩

theorem b2_J_ncol (cfg : Cfg E R N Q w a) : ¬ Sol (b2_J E Q w a) R N 5 := by
  rintro ⟨c, hc1, hc2, hf⟩
  have h := b2_lift cfg (X := ∅) (notMem_empty w) hc1 (fun _ _ => Subset.rfl) hf (fun g hg _ => hc2 g hg)
  refine cfg.hM.fail (sol_sub h ?_)
  intro e he
  exact mem_filter.mpr ⟨he, disjoint_empty_right e⟩

theorem b2_J_rem (cfg : Cfg E R N Q w a) {v : V} (hv : v ≠ w)
    (hr : Can (b2_J E Q w a) R N 5 v) : Can E R N 5 v := by
  obtain ⟨c, hc1, hc2, hf⟩ := hr
  have h := b2_lift cfg (X := {v}) (fun h => hv (mem_singleton.mp h).symm) hc1
    (fun _ _ => erase_subset _ _) hf (fun g hg hd => hc2 g (mem_del.mpr ⟨hg, disjoint_singleton_right.mp hd⟩))
  show Sol (del E v) R (Drop N v) 5
  refine sol_sub h ?_
  intro e he
  obtain ⟨heE, hve⟩ := mem_del.mp he
  exact mem_filter.mpr ⟨heE, disjoint_singleton_right.mpr hve⟩

theorem b2_J_rem_w (cfg : Cfg E R N Q w a) : Can (b2_J E Q w a) R N 5 w := by
  obtain ⟨c, hc1, hf, hc2⟩ := clique_exists_col cfg.hM cfg.hQc cfg.hQr
  refine ⟨c, hc1, fun g hg => ?_,Fit.drop hf w⟩
  obtain ⟨hgJ, hwg⟩ := mem_del.mp hg
  obtain ⟨hgE, hgd⟩ := b2_J_now hgJ hwg
  exact hc2 g hgE hgd

theorem b2_J_deg_w (cfg : Cfg E R N Q w a) : deg (b2_J E Q w a) R N w = 5 := by
  have h1 := lower (b2_J_wf cfg) cfg.hM.rows (b2_J_ncol cfg) (b2_J_rem_w cfg)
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
  have h5 := b2_inter_card cfg.hM cfg.hQc cfg.hQ cfg.hQr cfg.haQ
  have h6 := cfg.Dw3
  unfold deg hdeg at h1 ⊢
  omega

theorem b2_J_deg_le (cfg : Cfg E R N Q w a) {v : V} (hv : v ≠ w) :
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

theorem b2_J_mhyp (cfg : Cfg E R N Q w a) (hw : Can E R N 5 w) :
    Input (b2_J E Q w a) R N := by
  have hw5 := b2_J_deg_w cfg
  refine restore_bound cfg.hM (b2_J_wf cfg) (b2_J_ncol cfg) ⟨_,b2_J_rem_w cfg⟩ ?_ ?_ ?_
  · intro v hv
    by_cases h : v = w
    · exact h.symm ▸ hw
    exact b2_J_rem cfg h hv
  · intro v
    by_cases h : v = w
    · subst v
      have := lower cfg.hM.wf cfg.hM.rows cfg.hM.fail hw
      unfold deg at hw5 this
      omega
    exact b2_J_deg_le cfg h
  · intro u v hu hv he
    have ne : ∀ x, Hot (b2_J E Q w a) R N x → x ≠ w := by
      rintro x ⟨_,hx⟩ rfl
      omega
    exact ⟨he.1,b2_J_pair he.2 (ne _ hu) (ne _ hv)⟩

theorem b2_J_verts (cfg : Cfg E R N Q w a) :
    (verts (b2_J E Q w a)).card < (verts E).card := by
  have haV : a ∈ verts E := by
    apply hdeg_pos_iff.mp
    have := (clean_degree cfg.hM (cfg.hQr a cfg.haQ)).1
    omega
  have hwV : w ∈ verts E := by
    obtain ⟨g, hg⟩ : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).Nonempty := by
      rw [← card_pos]
      have := cfg.Dw3
      split at this <;> omega
    obtain ⟨hg1, -⟩ := mem_filter.mp hg
    exact mem_verts.mpr ⟨g, (mem_filter.mp hg1).1, (mem_filter.mp hg1).2⟩
  have hsub : verts (b2_J E Q w a) ⊆ (verts E).erase a := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := mem_verts.mp hx
    refine mem_erase.mpr
      ⟨fun h : x = a => disjoint_left.mp (b2_J_disj cfg hg) hxg (h ▸ cfg.haQ), ?_⟩
    rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
    · exact mem_verts.mpr ⟨g, h.1, hxg⟩
    · rw [hge] at hxg
      rcases mem_insert.mp hxg with hxw | hxe
      · rw [hxw]
        exact hwV
      · exact mem_verts.mpr ⟨e, he, (mem_erase.mp hxe).2⟩
  exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem haV)

theorem b2_reduce (cfg : Cfg E R N Q w a) (hw : Can E R N 5 w) (hK6 : ¬ HasK6 E) (IH : Smaller E R N) :
    ∃ K : Finset V, K.card = 5 ∧ OClique E K ∧ (∀ k ∈ K, Can E R N 5 k ∧ k ∉ Q ∧ k ≠ w) ∧
      (∀ y, y ∉ Q → ({w, y} : Finset V) ∈ E → y ∈ K) ∧
      (∃ y₁ ∈ K, ∃ y₂ ∈ K, y₁ ≠ y₂ ∧ ({w, y₁} : Finset V) ∈ E ∧ ({w, y₂} : Finset V) ∈ E) ∧
      (∃ z ∈ K, ({w, z} : Finset V) ∉ E) ∧
      ∀ k ∈ K, ({w, k} : Finset V) ∈ E ∨ ({a, k} : Finset V) ∈ E := by
  obtain ⟨K, hKc, hK⟩ := IH _ (b2_J_verts cfg) (b2_J_mhyp cfg hw)
  have hwK : w ∈ K := by
    by_contra hwK
    exact hK6 ⟨K, hKc, fun u hu v hv huv => b2_J_pair (hK u hu v hv huv)
      (fun h : u = w => hwK (h ▸ hu)) (fun h : v = w => hwK (h ▸ hv))⟩
  have hK'c : (K.erase w).card = 5 := by
    rw [card_erase_of_mem hwK, hKc]
  have hwK' : w ∉ K.erase w := notMem_erase w K
  have hstar : ∀ k ∈ K.erase w, ({w, k} : Finset V) ∈ b2_J E Q w a := fun k hk =>
    hK w hwK k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm
  have hall : ∀ g ∈ b2_J E Q w a, w ∈ g → ∃ k ∈ K.erase w, g = {w, k} := fun g hg hwg =>
    b2_star_eq hwK' hstar (by rw [hK'c]; exact (base_le w _ R N).trans (b2_J_deg_w cfg).le) hg hwg
  have hDw : ∀ g ∈ (E.filter fun e => w ∈ e).filter fun e => Disjoint e Q,
      ∃ k ∈ K.erase w, g = {w, k} := by
    intro g hg
    obtain ⟨hg1, hgd⟩ := mem_filter.mp hg
    obtain ⟨hgE, hwg⟩ := mem_filter.mp hg1
    exact hall g (b2_mem_J.mpr (Or.inl ⟨hgE, hgd⟩)) hwg
  refine ⟨K.erase w, hK'c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    exact b2_J_pair (hK u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv) (mem_erase.mp hu).1
      (mem_erase.mp hv).1
  · intro k hk
    have hkw := (mem_erase.mp hk).1
    refine ⟨b2_J_rem cfg hkw (propagate (b2_J_wf cfg) cfg.hM.rows (b2_J_rem_w cfg)
      (b2_J_deg_w cfg).le (hstar k hk) (by simp) (by simp)), ?_, hkw⟩
    intro hkQ
    exact disjoint_left.mp (b2_J_disj cfg (hstar k hk)) (by simp) hkQ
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
      have h2 := cfg.hM.wf _ hy
      rw [h] at h2
      simp at h2
    rw [b2_pair_inj hyw hkeq]
    exact hk
  · have h3 := cfg.Dw3
    obtain ⟨g₁, hg₁, g₂, hg₂, hne⟩ := one_lt_card.mp (by
      split at h3 <;> omega :
      1 < ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card)
    obtain ⟨k₁, hk₁, hgk₁⟩ := hDw g₁ hg₁
    obtain ⟨k₂, hk₂, hgk₂⟩ := hDw g₂ hg₂
    refine ⟨k₁, hk₁, k₂, hk₂, fun h => hne (by rw [hgk₁, hgk₂, h]), ?_, ?_⟩
    · rw [← hgk₁]
      exact (mem_filter.mp (mem_filter.mp hg₁).1).1
    · rw [← hgk₂]
      exact (mem_filter.mp (mem_filter.mp hg₂).1).1
  · by_contra hno
    have hallE : ∀ k ∈ K.erase w, ({w, k} : Finset V) ∈ E := by
      intro k hk
      by_contra hn
      exact hno ⟨k, hk, hn⟩
    have hsub : ((K.erase w).image fun k => ({w, k} : Finset V)) ⊆
        (E.filter fun e => w ∈ e).filter fun e => Disjoint e Q := by
      intro g hg
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hg
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hallE k hk, by simp⟩,
        b2_J_disj cfg (hstar k hk)⟩
    have hle := card_le_card hsub
    rw [b2_star_card hwK', hK'c] at hle
    have := cfg.Dw3
    omega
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

end Moon.InnerProof

end

/-! ## MoonInner.K5 -/

section
/- Adapted from Hyper.CliqueSingle. -/
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {R : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)}

theorem alternatives (h : Input E R N) {v : V} (hc : Can E R N 5 v) :
    hdeg E v ≤ 5 ∨ deg E R N v = 6 := by
  have := h.degree v hc
  have := base_le v E R N
  omega

theorem tails_single_false (hM : Input E R N) (hK6 : ¬ HasK6 E) (IH : Smaller E R N) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Clear E R N u) {w : V}
    (hS : tails E Q = {w}) : False := by
  obtain ⟨hwr, hw6, a, b, hab, ha6, hb6, cfga, cfgb⟩ := b2_partA hM hK6 hQc hQ hQr hS
  obtain ⟨K₁, hK₁c, hK₁, hK₁r, -, ⟨y₁, hy₁, y₂, hy₂, hy12, hwy₁, hwy₂⟩, -, hK₁a⟩ :=
    b2_reduce cfga hwr hK6 IH
  obtain ⟨K₂, hK₂c, hK₂, hK₂r, hK₂Y, -, ⟨z, hz, hwz⟩, hK₂b⟩ := b2_reduce cfgb hwr hK6 IH
  have haQ := cfga.haQ
  have hbQ := cfgb.haQ
  -- a neighbour of `w` in `K₁` of degree five
  have hy : ∃ y ∈ K₁, ({w, y} : Finset V) ∈ E ∧ hdeg E y ≤ 5 := by
    rcases alternatives hM (hK₁r y₁ hy₁).1 with h | h1
    · exact ⟨y₁, hy₁, hwy₁, h⟩
    · rcases alternatives hM (hK₁r y₂ hy₂).1 with h | h2
      · exact ⟨y₂, hy₂, hwy₂, h⟩
      · exact absurd (hM.matching w y₁ y₂ hwr hw6 (hK₁r y₁ hy₁).1 h1 (hK₁r y₂ hy₂).1 h2
          ⟨(hK₁r y₁ hy₁).2.2.symm, hwy₁⟩ ⟨(hK₁r y₂ hy₂).2.2.symm, hwy₂⟩) hy12
  obtain ⟨y, hy, hwy, hy5⟩ := hy
  have hyQ := (hK₁r y hy).2.1
  have hyw := (hK₁r y hy).2.2
  have hyK₂ : y ∈ K₂ := hK₂Y y hyQ hwy
  have hzy : z ≠ y := by
    intro h
    rw [h] at hwz
    exact hwz hwy
  have hyz : ({y, z} : Finset V) ∈ E := hK₂ y hyK₂ z hz hzy.symm
  -- all edges through `y`
  have hSy : y ∉ insert w (K₁.erase y) := by
    simp only [mem_insert, mem_erase, not_or]
    exact ⟨hyw, fun h => h.1 rfl⟩
  have hSE : ∀ k ∈ insert w (K₁.erase y), ({y, k} : Finset V) ∈ E := by
    intro k hk
    rcases mem_insert.mp hk with hk | hk
    · rw [hk, pair_comm]
      exact hwy
    · exact hK₁ y hy k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm
  have hSc : (insert w (K₁.erase y)).card = 5 := by
    have h1 : w ∉ K₁.erase y := fun h => (hK₁r w (mem_erase.mp h).2).2.2 rfl
    have h2 := card_insert_of_notMem h1
    have h3 := card_erase_of_mem hy
    omega
  obtain ⟨k, hk, hkeq⟩ := b2_star_eq hSy hSE (by rw [hSc]; exact hy5) hyz (by simp)
  have hzk : z = k := b2_pair_inj hzy hkeq
  have hzK₁ : z ∈ K₁ := by
    rw [← hzk] at hk
    rcases mem_insert.mp hk with h | h
    · exact absurd h (hK₂r z hz).2.2
    · exact (mem_erase.mp h).2
  have hzQ := (hK₂r z hz).2.1
  have haz : ({a, z} : Finset V) ∈ E := (hK₁a z hzK₁).resolve_left hwz
  have hbz : ({b, z} : Finset V) ∈ E := (hK₂b z hz).resolve_left hwz
  have hza : z ≠ a := fun h => hzQ (h ▸ haQ)
  have hzb : z ≠ b := fun h => hzQ (h ▸ hbQ)
  have hza' : ({z, a} : Finset V) ∈ E := by
    rw [pair_comm]
    exact haz
  have hzb' : ({z, b} : Finset V) ∈ E := by
    rw [pair_comm]
    exact hbz
  -- six edges through `z`
  have hS'z : z ∉ insert a (insert b (K₁.erase z)) := by
    simp only [mem_insert, mem_erase, not_or]
    exact ⟨hza, hzb, fun h => h.1 rfl⟩
  have hS'E : ∀ k ∈ insert a (insert b (K₁.erase z)), ({z, k} : Finset V) ∈ E := by
    intro k hk
    rcases mem_insert.mp hk with hk | hk
    · rw [hk]
      exact hza'
    · rcases mem_insert.mp hk with hk | hk
      · rw [hk]
        exact hzb'
      · exact hK₁ z hzK₁ k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm
  have hS'c : (insert a (insert b (K₁.erase z))).card = 6 := by
    have h1 : b ∉ K₁.erase z := fun h => (hK₁r b (mem_erase.mp h).2).2.1 hbQ
    have h2 : a ∉ insert b (K₁.erase z) := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact hab h
      · exact (hK₁r a (mem_erase.mp h).2).2.1 haQ
    have h3 := card_insert_of_notMem h2
    have h4 := card_insert_of_notMem h1
    have h5 := card_erase_of_mem hzK₁
    omega
  have h6 := b2_star_le hS'z hS'E
  have h6' := hM.degree z (hK₂r z hz).1
  have hz6 : deg E R N z = 6 := by have := base_le z E R N; omega
  exact hab (hM.matching z a b (hK₂r z hz).1 hz6 (hQr a haQ).1 ((hQr a haQ).hot ha6).2
    (hQr b hbQ).1 ((hQr b hbQ).hot hb6).2 ⟨hza, hza'⟩ ⟨hzb, hzb'⟩)

theorem forceK6 (hM : Input E R N) (IH : Smaller E R N) {X : Finset V}
    (hX : Selected E R N X) (hk : HasK5 (side E X)) : HasK6 E := by
  by_contra hK6
  obtain ⟨Q,hQc,hQ,hQr⟩ := hX.clique hM hk
  have h1 := tails_card_le_one hM hK6 IH hQc hQ hQr
  have h2 := (tails_nonempty hM hQc hQ hQr).card_pos
  obtain ⟨w,hw⟩ := card_eq_one.mp (show (tails E Q).card = 1 by omega)
  exact tails_single_false hM hK6 IH hQc hQ hQr hw

end Moon.InnerProof

end

/-! ## MoonInner.Ore -/

section
/- Adapted from Hyper.O5Reduction. -/
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {R : Finset V} {N : V → Finset V}
variable {E : Finset (Finset V)} {X : Finset V} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}

local notation "𝒩" => o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
local notation "𝒪" => o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂

structure OSelection (E : Finset (Finset V)) (R : Finset V) (N : V → Finset V) (X : Finset V)
    (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) : Prop where
  b : Input E R N
  t : Selected E R N X
  ok : ∀ v ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, Can (side E X) R (left N X) 4 v

theorem raw_match (hM : Input E R N) (v a b : V) (hv : Clear E R N v) (dv : hdeg E v = 6)
    (ha : Clear E R N a) (da : hdeg E a = 6) (hb : Clear E R N b) (db : hdeg E b = 6) :
    OAdj E v a → OAdj E v b → a = b :=
  hM.matching v a b hv.1 (hv.hot dv).2 ha.1 (ha.hot da).2 hb.1 (hb.hot db).2

theorem o5r_base (hX : OSelection E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
    (hO : IsO5 (side E X) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V} (hu : u ∈ 𝒩) :
    Can (side E X) R (left N X) 4 u ∧ u ∉ X ∧ Clear E R N u := by
  have hc := hX.ok u hu
  have hn := (mem_sdiff.mp (hX.t.choice.drop hX.b hc).1).2
  refine ⟨hc,hn,hX.t.choice.lift hX.b.toBound hc,hX.t.clear hX.b hc ?_⟩
  simp only [o5Verts,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [hO.hdeg_t₁.ge,hO.hdeg_t₂.ge,hO.hdeg_t₃.ge,le_trans (by decide : 4 ≤ 5) hO.hdeg_x.ge,
    le_trans (by decide : 4 ≤ 5) hO.hdeg_y.ge,hO.hdeg_f₁.ge,hO.hdeg_f₂.ge,hO.hdeg_g₁.ge,hO.hdeg_g₂.ge]

theorem OSelection.contact (hX : OSelection E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
    (v : V) (hc : Can (side E X) R (left N X) 4 v) (hd : hdeg (side E X) v = 5) :
    hdeg E v = 6 ∧ ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X ∧ ∀ w ∈ e, w ≠ v → Hot E R N w := by
  have hn := hX.t.clear hX.b hc (by omega)
  have hn' : v ∉ R.biUnion (left N X) := by
    intro he
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp he
    exact hn (mem_biUnion.mpr ⟨_,hi,(mem_sdiff.mp hv).1⟩)
  obtain ⟨hv,tail⟩ := hX.t.tails v hc ((unpinned hn').trans hd)
  exact ⟨(unpinned hn).symm.trans hv.2,tail⟩

/-- An edge through `u` whose other members lie in `X` is an extra edge. -/
theorem o5r_edge_xt (hM : Input E R N) (hX : OSelection E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V}
    {e : Finset V} (he : e ∈ E) (hue : u ∈ e) (heX : e.erase u ⊆ X) : e ∈ o5r_xt E 𝒪 u := by
  refine o5r_mem_xt.mpr ⟨he, hue, fun heO => ?_⟩
  obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e he) hue
  exact (o5r_base hX hO (o5Edges_sub heO hp1)).2.1 (heX (mem_erase.mpr ⟨hp2, hp1⟩))

/-- The unique extra edge at a vertex with one extra edge has its other members in `X`. -/
theorem o5r_tail (hM : Input E R N) (hX : OSelection E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V} (hu : u ∈ 𝒩)
    (h1 : (o5r_xt E 𝒪 u).card = 1) {g : Finset V} (hg : g ∈ o5r_xt E 𝒪 u) : g.erase u ⊆ X := by
  obtain ⟨e, he, hue, heX⟩ := hX.t.choice.bind hM.toBound (o5r_base hX hO hu).1
  have := card_le_one.mp h1.le g hg e (o5r_edge_xt hM hX hO he hue heX)
  rw [this]
  exact heX

/-- `x` has degree six, one extra edge, and the other members of that edge are high. -/
theorem o5r_at_x (hM : Input E R N) (hX : OSelection E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    hdeg E x = 6 ∧ (o5r_xt E 𝒪 x).card = 1 ∧
      ∀ g ∈ o5r_xt E 𝒪 x, ∀ w ∈ g, w ≠ x → Hot E R N w := by
  obtain ⟨h6, e, he, hxe, heX, hhigh⟩ := hX.contact x (o5r_base hX hO o5r_x_mem).1 hO.hdeg_x
  have h3 := o5r_hdeg hO (o5r_x_mem (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (x := x) (y := y)
    (f₁ := f₁) (f₂ := f₂) (g₁ := g₁) (g₂ := g₂))
  have h5 := hO.hdeg_x
  have h1 : (o5r_xt E 𝒪 x).card = 1 := by omega
  refine ⟨h6, h1, fun g hg => ?_⟩
  have := card_le_one.mp h1.le g hg e (o5r_edge_xt hM hX hO he hxe heX)
  rw [this]
  exact hhigh

/-- The same at `y`. -/
theorem o5r_at_y (hX : OSelection E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    hdeg E y = 6 ∧ (o5r_xt E 𝒪 y).card = 1 := by
  obtain ⟨h6, -⟩ := hX.contact y (o5r_base hX hO o5r_y_mem).1 hO.hdeg_y
  have h3 := o5r_hdeg hO (o5r_y_mem (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (x := x) (y := y)
    (f₁ := f₁) (f₂ := f₂) (g₁ := g₁) (g₂ := g₂))
  have h5 := hO.hdeg_y
  exact ⟨h6, by omega⟩

/-- A triangle vertex has exactly one extra edge. -/
theorem o5r_card_T (hM : Input E R N) (hX : OSelection E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {t : V}
    (ht : t ∈ ({t₁, t₂, t₃} : Finset V)) :
    (o5r_xt E 𝒪 t).card = 1 := by
  have htN : t ∈ 𝒩 := o5r_T_sub ht
  obtain ⟨-, -, hr5⟩ := o5r_base hX hO htN
  have h4 : hdeg (inside E (verts E \ X)) t = 4 := by
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    exacts [hO.hdeg_t₁, hO.hdeg_t₂, hO.hdeg_t₃]
  have h3 := o5r_hdeg hO htN
  obtain ⟨h5,h6⟩ := clean_degree hM hr5
  have hne : hdeg E t ≠ 6 := by
    intro h66
    obtain ⟨ax, ay⟩ := o5r_adjT hO.nodup (o5r_sub hO) ht
    exact o5r_xy hO.nodup (raw_match hM t x y hr5 h66 (o5r_base hX hO o5r_x_mem).2.2
      (o5r_at_x hM hX hO).1 (o5r_base hX hO o5r_y_mem).2.2 (o5r_at_y hX hO).1 ax ay)
  omega

/-- A vertex of the four-clique has one or two extra edges; with two it is high. -/
theorem o5r_card_F (hM : Input E R N) (hX : OSelection E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {f : V}
    (hf : f ∈ ({f₁, f₂, g₁, g₂} : Finset V)) :
    (o5r_xt E 𝒪 f).card ≤ 2 ∧ ((o5r_xt E 𝒪 f).card ≠ 1 → hdeg E f = 6) := by
  have hfN : f ∈ 𝒩 := o5r_F_sub hf
  obtain ⟨-, -, hr5⟩ := o5r_base hX hO hfN
  have h4 : hdeg (inside E (verts E \ X)) f = 4 := by
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [hO.hdeg_f₁, hO.hdeg_f₂, hO.hdeg_g₁, hO.hdeg_g₂]
  have h3 := o5r_hdeg hO hfN
  obtain ⟨h5,h6⟩ := clean_degree hM hr5
  exact ⟨by omega, fun h => by omega⟩

/-- At most one vertex of the four-clique has two extra edges. -/
theorem o5r_uniq (hM : Input E R N) (hX : OSelection E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {f f' : V}
    (hf : f ∈ ({f₁, f₂, g₁, g₂} : Finset V)) (hf' : f' ∈ ({f₁, f₂, g₁, g₂} : Finset V))
    (h1 : (o5r_xt E 𝒪 f).card ≠ 1) (h1' : (o5r_xt E 𝒪 f').card ≠ 1) :
    f = f' := by
  by_contra hne
  have h6 := (o5r_card_F hM hX hO hf).2 h1
  have h6' := (o5r_card_F hM hX hO hf').2 h1'
  have hr := (o5r_base hX hO (o5r_F_sub hf)).2.2
  have hr' := (o5r_base hX hO (o5r_F_sub hf')).2.2
  have hadj := o5r_adjFF (o5r_sub hO) hf hf' hne
  obtain ⟨hxy, -, -⟩ := o5r_adjF hO.nodup (o5r_sub hO) hf
  obtain ⟨-, hf'x, hf'y⟩ := o5r_adjF hO.nodup (o5r_sub hO) hf'
  rcases hxy with ha | ha
  · exact hf'x (raw_match hM f f' x hr h6 hr' h6' (o5r_base hX hO o5r_x_mem).2.2
      (o5r_at_x hM hX hO).1 hadj ha)
  · exact hf'y (raw_match hM f f' y hr h6 hr' h6' (o5r_base hX hO o5r_y_mem).2.2
      (o5r_at_y hX hO).1 hadj ha)

/-- A vertex of the component without exactly one extra edge lies in the four-clique. -/
theorem o5r_in_F (hM : Input E R N) (hX : OSelection E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V} (hu : u ∈ 𝒩)
    (h1 : (o5r_xt E 𝒪 u).card ≠ 1) : u ∈ ({f₁, f₂, g₁, g₂} : Finset V) := by
  have hT := fun t ht => o5r_card_T hM hX hO (t := t) ht
  have hx := (o5r_at_x hM hX hO).2.1
  have hy := (o5r_at_y hX hO).2
  simp only [o5Verts, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (hT _ (by simp)) h1
  · exact absurd (hT _ (by simp)) h1
  · exact absurd (hT _ (by simp)) h1
  · exact absurd hx h1
  · exact absurd hy h1
  all_goals simp

/-- An extra edge meets the component in one vertex only. -/
theorem o5r_one (hM : Input E R N) (hX : OSelection E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {g : Finset V} (hg : g ∈ E)
    (hgO : g ∉ 𝒪) {u u' : V} (hu : u ∈ g) (hu' : u' ∈ g) (huN : u ∈ 𝒩) (hu'N : u' ∈ 𝒩) :
    u = u' := by
  by_contra hne
  have key : ∀ a b : V, a ∈ g → b ∈ g → a ∈ 𝒩 → b ∈ 𝒩 → a ≠ b → (o5r_xt E 𝒪 b).card ≠ 1 := by
    intro a b ha hb haN hbN hab h1
    have h2 := o5r_tail hM hX hO hbN h1 (o5r_mem_xt.mpr ⟨hg, hb, hgO⟩)
    exact (o5r_base hX hO haN).2.1 (h2 (mem_erase.mpr ⟨hab, ha⟩))
  have h1 := key u u' hu hu' huN hu'N hne
  have h2 := key u' u hu' hu hu'N huN (Ne.symm hne)
  exact hne (o5r_uniq hM hX hO (o5r_in_F hM hX hO huN h2) (o5r_in_F hM hX hO hu'N h1) h2 h1)

/-- The position of the nine vertices in `E`: everything the reduction uses. -/
structure OLoc (E : Finset (Finset V)) (R : Finset V) (N : V → Finset V) (X : Finset V) (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) :
    Prop where
  hM : Input E R N
  nodup : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup
  sub : o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ ⊆ E
  notX : ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, u ∉ X
  rem : ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, Clear E R N u
  one : ∀ g ∈ E, g ∉ o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ → ∀ u ∈ g, ∀ u' ∈ g,
    u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ → u' ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ → u = u'
  tail : ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂,
    (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) u).card = 1 →
      ∀ g ∈ o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) u, g.erase u ⊆ X
  cx : (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) x).card = 1
  cy : (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) y).card = 1
  ct : ∀ t ∈ ({t₁, t₂, t₃} : Finset V),
    (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) t).card = 1
  cf : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V),
    (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) f).card ≤ 2
  uniq : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), ∀ f' ∈ ({f₁, f₂, g₁, g₂} : Finset V),
    (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) f).card ≠ 1 →
      (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) f').card ≠ 1 → f = f'
  hx6 : hdeg E x = 6
  hy6 : hdeg E y = 6
  high : ∀ g ∈ o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) x, ∀ w ∈ g, w ≠ x →
    Hot E R N w

/-- Step 1 of the reduction. -/
theorem o5r_loc {E : Finset (Finset V)} {X : Finset V} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (hM : Input E R N) (hX : OSelection E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    OLoc E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ where
  hM := hM
  nodup := hO.nodup
  sub := o5r_sub hO
  notX := fun _ hu => (o5r_base hX hO hu).2.1
  rem := fun _ hu => (o5r_base hX hO hu).2.2
  one := fun _ hg hgO _ hu _ hu' huN hu'N => o5r_one hM hX hO hg hgO hu hu' huN hu'N
  tail := fun _ hu h1 _ hg => o5r_tail hM hX hO hu h1 hg
  cx := (o5r_at_x hM hX hO).2.1
  cy := (o5r_at_y hX hO).2
  ct := fun _ ht => o5r_card_T hM hX hO ht
  cf := fun _ hf => (o5r_card_F hM hX hO hf).1
  uniq := fun _ hf _ hf' h1 h1' => o5r_uniq hM hX hO hf hf' h1 h1'
  hx6 := (o5r_at_x hM hX hO).1
  hy6 := (o5r_at_y hX hO).1
  high := (o5r_at_x hM hX hO).2.2
end Moon.InnerProof

end
