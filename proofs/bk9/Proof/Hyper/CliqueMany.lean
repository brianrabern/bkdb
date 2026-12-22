import Hyper.Tails

/-!
# The set `S` has at most one vertex (v3 note A-020 §2, many tails)

`hM : MHyp E`, `Q` is an ordinary clique of five removable vertices, `S = tails E Q`.

`tails_card_le_one`: if `E` has no ordinary six-clique and the matching theorem holds for all
hypergraphs with fewer vertices, then `S` has at most one vertex.

Suppose `S` has at least two vertices.  Let `D` be the edges of `E` disjoint from `Q` (`b1_D`) and
`J = D + S` (`b1_J`).

* `b1_wf`, `b1_ncol`, `b1_rem_tail`: `J` is well formed, not 5-colourable, and every vertex of `S`
  is removable in `J`.
* `b1_lift`: a vertex removable in `J` is removable in `E`.
* `b1_hdeg_le`, `b1_hdeg_two`: degrees in `J` are at most those in `E`, with one to spare at a
  vertex in two edges of `E` that meet `Q`.
* `b1_pair_false`, `b1_mhyp`: `J` satisfies `MHyp`.
* `b1_verts_lt`: `J` has fewer vertices than `E`.
* `b1_mates`, `b1_all_rem`: in a hypergraph satisfying `MHyp`, a six-clique with one removable
  vertex consists of removable vertices.
* `b1_colour`: a six-set of removable vertices of `E` in which every pair but one is an edge gives
  a 5-colouring of `E`.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

/-- The edges of `E` disjoint from `Q`. -/
def b1_D (E : Finset (Finset V)) (Q : Finset V) : Finset (Finset V) :=
  E.filter fun e => Disjoint e Q

/-- The edges of `E` disjoint from `Q`, together with the new edge `tails E Q`. -/
noncomputable def b1_J (E : Finset (Finset V)) (Q : Finset V) : Finset (Finset V) :=
  insert (tails E Q) (b1_D E Q)

theorem b1_mem_D {Q e : Finset V} : e ∈ b1_D E Q ↔ e ∈ E ∧ Disjoint e Q := by
  simp only [b1_D, mem_filter]

theorem b1_mem_J {Q e : Finset V} :
    e ∈ b1_J E Q ↔ e = tails E Q ∨ (e ∈ E ∧ Disjoint e Q) := by
  simp only [b1_J, mem_insert, b1_mem_D]

theorem b1_D_sub {Q : Finset V} : b1_D E Q ⊆ E := filter_subset _ _

/-- No edge of `J` contains a vertex of `Q`. -/
theorem b1_notMem_of_mem_J {Q e : Finset V} (he : e ∈ b1_J E Q) {u : V} (hu : u ∈ Q) :
    u ∉ e := by
  rcases b1_mem_J.mp he with rfl | ⟨-, hdis⟩
  · exact fun h => tails_notMem h hu
  · exact fun h => disjoint_left.mp hdis h hu

/-! ### Steps 1 to 3 -/

theorem b1_wf (hM : MHyp E) {Q : Finset V} (h2 : 2 ≤ (tails E Q).card) : WF (b1_J E Q) := by
  intro e he
  rcases b1_mem_J.mp he with rfl | ⟨he, -⟩
  · exact h2
  · exact hM.wf e he

theorem b1_ncol (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : ¬ HCol (b1_J E Q) 5 := by
  rintro ⟨c, hc1, hc2⟩
  obtain ⟨d, -, hd, -⟩ := tails_mono hM hQc hQ hQr hc1
    (fun e he hdis => hc2 e (b1_mem_J.mpr (Or.inr ⟨he, hdis⟩)))
  obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (b1_mem_J.mpr (Or.inl rfl))
  exact hab ((hd a ha).trans (hd b hb).symm)

theorem b1_rem_tail (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {s : V} (hs : s ∈ tails E Q) : Rem (b1_J E Q) 5 s := by
  obtain ⟨c, hc1, hc2⟩ := clique_exists_col hM hQc hQr
  refine ⟨c, hc1, fun e he => ?_⟩
  obtain ⟨heJ, hse⟩ := mem_del.mp he
  rcases b1_mem_J.mp heJ with rfl | ⟨he, hdis⟩
  · exact absurd hs hse
  · exact hc2 e he hdis

/-! ### Step 4: lifting -/

/-- A vertex removable in `J` is removable in `E`. -/
theorem b1_lift (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V} (hw : Rem (b1_J E Q) 5 w) : Rem E 5 w := by
  obtain ⟨c, hc1, hc2⟩ := hw
  refine clique_extend hM hQc hQ hQr (E₁ := del E w) (fun e he => (mem_del.mp he).1) hc1 ?_ ?_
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

/-! ### Step 5: degrees -/

theorem b1_hdeg_J_le {Q : Finset V} (v : V) :
    hdeg (b1_J E Q) v ≤ hdeg (b1_D E Q) v + 1 := by
  unfold hdeg b1_J
  rw [filter_insert]
  split_ifs
  · exact card_insert_le _ _
  · omega

theorem b1_hdeg_J_notMem {Q : Finset V} {v : V} (hv : v ∉ tails E Q) :
    hdeg (b1_J E Q) v ≤ hdeg (b1_D E Q) v := by
  unfold hdeg b1_J
  rw [filter_insert]
  simp only [hv, ite_false]
  exact le_rfl

theorem b1_hdeg_D_add {Q : Finset V} {v : V} {T : Finset (Finset V)}
    (hT : ∀ e ∈ T, e ∈ E ∧ v ∈ e ∧ ¬ Disjoint e Q) :
    hdeg (b1_D E Q) v + T.card ≤ hdeg E v := by
  unfold hdeg
  rw [← card_union_of_disjoint]
  · refine card_le_card fun e he => ?_
    rcases mem_union.mp he with h | h
    · obtain ⟨h1, h2⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(b1_mem_D.mp h1).1, h2⟩
    · exact mem_filter.mpr ⟨(hT e h).1, (hT e h).2.1⟩
  · rw [disjoint_left]
    intro e he heT
    exact (hT e heT).2.2 (b1_mem_D.mp (mem_filter.mp he).1).2

/-- Degrees do not grow from `E` to `J`. -/
theorem b1_hdeg_le {Q : Finset V} (v : V) : hdeg (b1_J E Q) v ≤ hdeg E v := by
  by_cases hv : v ∈ tails E Q
  · obtain ⟨u, hu, -, e, he, heQ, hve, -⟩ := mem_tails.mp hv
    have h1 := b1_hdeg_J_le (E := E) (Q := Q) v
    have h2 := b1_hdeg_D_add (E := E) (Q := Q) (v := v) (T := {e}) (by
      intro e' he'
      rw [mem_singleton] at he'
      subst he'
      exact ⟨he, hve, fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ) hu⟩)
    rw [card_singleton] at h2
    omega
  · exact (b1_hdeg_J_notMem hv).trans (hdeg_mono b1_D_sub v)

/-- A vertex in two edges of `E` that meet `Q` loses a degree in `J`. -/
theorem b1_hdeg_two {Q : Finset V} {v : V} {e₁ e₂ : Finset V} (h1 : e₁ ∈ E) (h2 : e₂ ∈ E)
    (hne : e₁ ≠ e₂) (hv1 : v ∈ e₁) (hv2 : v ∈ e₂) (hd1 : ¬ Disjoint e₁ Q)
    (hd2 : ¬ Disjoint e₂ Q) : hdeg (b1_J E Q) v + 1 ≤ hdeg E v := by
  have h1' := b1_hdeg_J_le (E := E) (Q := Q) v
  have h2' := b1_hdeg_D_add (E := E) (Q := Q) (v := v) (T := {e₁, e₂}) (by
    intro e he
    rw [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨h1, hv1, hd1⟩
    · exact ⟨h2, hv2, hd2⟩)
  rw [card_pair hne] at h2'
  omega

/-! ### Step 6: `J` satisfies the hypotheses -/

/-- `S` is not a pair of two vertices of degree six in `J`. -/
theorem b1_pair_false (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {p q : V} (hS : tails E Q = {p, q})
    (hp : hdeg (b1_J E Q) p = 6) (hq : hdeg (b1_J E Q) q = 6) : False := by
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
  have hshare : ∀ x ∈ tails E Q, hdeg (b1_J E Q) x = 6 → ∀ u ∈ Q, ∀ u' ∈ Q, u ≠ u' →
      (∃ e ∈ E, e ∩ Q = {u} ∧ x ∈ e) → (∃ e ∈ E, e ∩ Q = {u'} ∧ x ∈ e) → False := by
    rintro x hx hx6 u hu u' hu' hne ⟨e, he, heQ, hxe⟩ ⟨e', he', heQ', hxe'⟩
    have hee : e ≠ e' := by
      rintro rfl
      rw [heQ] at heQ'
      exact hne (singleton_injective heQ')
    have h1 := b1_hdeg_two (Q := Q) he he' hee hxe hxe'
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ) hu)
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ') hu')
    have h2 := hM.deg6 x (tails_rem hM hQr hx)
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

theorem b1_mhyp (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) (h2 : 2 ≤ (tails E Q).card) : MHyp (b1_J E Q) := by
  have lift6 : ∀ v, Rem (b1_J E Q) 5 v → hdeg (b1_J E Q) v = 6 →
      Rem E 5 v ∧ hdeg E v = 6 := by
    intro v hr h6
    have hr' := b1_lift hM hQc hQ hQr hr
    have h1 := hM.deg6 v hr'
    have h2 := b1_hdeg_le (E := E) (Q := Q) v
    exact ⟨hr', by omega⟩
  refine ⟨b1_wf hM h2, b1_ncol hM hQc hQ hQr, ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := tails_nonempty hM hQc hQ hQr
    exact ⟨s, b1_rem_tail hM hQc hQr hs⟩
  · intro v hr
    exact (b1_hdeg_le v).trans (hM.deg6 v (b1_lift hM hQc hQ hQr hr))
  · intro v a b hv hv6 ha ha6 hb hb6 hva hvb
    rcases b1_mem_J.mp hva.2 with h1 | h1
    · exact (b1_pair_false hM hQc hQ hQr h1.symm hv6 ha6).elim
    · rcases b1_mem_J.mp hvb.2 with h2' | h2'
      · exact (b1_pair_false hM hQc hQ hQr h2'.symm hv6 hb6).elim
      · exact hM.mat v a b (lift6 v hv hv6).1 (lift6 v hv hv6).2 (lift6 a ha ha6).1
          (lift6 a ha ha6).2 (lift6 b hb hb6).1 (lift6 b hb hb6).2 ⟨hva.1, h1.1⟩ ⟨hvb.1, h2'.1⟩

/-! ### Step 7: fewer vertices -/

theorem b1_verts_lt {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q) :
    (verts (b1_J E Q)).card < (verts E).card := by
  obtain ⟨u, hu⟩ : Q.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨u', hu', hne⟩ := exists_mem_ne (by omega : 1 < Q.card) u
  refine card_lt_card ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, hxe⟩ := mem_verts.mp hx
    rcases b1_mem_J.mp he with rfl | ⟨he, -⟩
    · obtain ⟨-, -, -, e, he, -, hxe', -⟩ := mem_tails.mp hxe
      exact mem_verts.mpr ⟨e, he, hxe'⟩
    · exact mem_verts.mpr ⟨e, he, hxe⟩
  · intro hsub
    have hmem : u ∈ verts (b1_J E Q) :=
      hsub (mem_verts.mpr ⟨{u, u'}, hQ u hu u' hu' hne.symm, by simp⟩)
    obtain ⟨e, he, hue⟩ := mem_verts.mp hmem
    exact b1_notMem_of_mem_J he hu hue

/-! ### Step 9: the six-clique of `J` consists of removable vertices -/

/-- In a six-clique through a removable vertex `w` of degree at most six, of any two other
vertices one is removable. -/
theorem b1_mates {G : Finset (Finset V)} (hwf : WF G) {K : Finset V} (hKc : K.card = 6)
    (hK : OClique G K) {w : V} (hw : w ∈ K) (hr : Rem G 5 w) (hd : hdeg G w ≤ 6) {m₁ m₂ : V}
    (h1 : m₁ ∈ K) (h2 : m₂ ∈ K) (h1w : m₁ ≠ w) (h2w : m₂ ≠ w) (h12 : m₁ ≠ m₂) :
    Rem G 5 m₁ ∨ Rem G 5 m₂ := by
  obtain ⟨c, hc1, hc2⟩ := hr
  -- distinct mates have distinct colours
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
  -- a mate is removable unless some edge through `w` blocks its colour
  have hgood : ∀ m, (¬ ∃ g ∈ G, w ∈ g ∧ m ∉ g ∧ ∀ s ∈ g, s ≠ w → c s = c m) → Rem G 5 m := by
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
  have hn1 : ¬ Rem G 5 m₁ := fun h => hcon (Or.inl h)
  have hn2 : ¬ Rem G 5 m₂ := fun h => hcon (Or.inr h)
  have hb1 : ∃ g ∈ G, w ∈ g ∧ m₁ ∉ g ∧ ∀ s ∈ g, s ≠ w → c s = c m₁ := by
    by_contra h
    exact hn1 (hgood m₁ h)
  have hb2 : ∃ g ∈ G, w ∈ g ∧ m₂ ∉ g ∧ ∀ s ∈ g, s ≠ w → c s = c m₂ := by
    by_contra h
    exact hn2 (hgood m₂ h)
  obtain ⟨g₁, hg₁, hwg₁, hm₁, hall₁⟩ := hb1
  obtain ⟨g₂, hg₂, hwg₂, hm₂, hall₂⟩ := hb2
  -- a blocking edge is not a pair inside `K`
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

/-- A six-clique with one removable vertex consists of removable vertices. -/
theorem b1_all_rem {G : Finset (Finset V)} (hMG : MHyp G) {K : Finset V} (hKc : K.card = 6)
    (hK : OClique G K) {w : V} (hw : w ∈ K) (hr : Rem G 5 w) : ∀ x ∈ K, Rem G 5 x := by
  classical
  have hNc : (K.filter fun x => ¬ Rem G 5 x).card ≤ 1 := by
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
    rcases b1_mates hMG.wf hKc hK hw hr (hMG.deg6 w hr) ha.1 hb.1 haw hbw hab with h | h
    · exact ha.2 h
    · exact hb.2 h
  have hsum := card_filter_add_card_filter_not (s := K) (fun x => Rem G 5 x)
  have hRK : (K.filter fun x => Rem G 5 x) ⊆ K := filter_subset _ _
  have hRcl : OClique G (K.filter fun x => Rem G 5 x) := fun u hu v hv huv =>
    hK u (hRK hu) v (hRK hv) huv
  have hRr : ∀ u ∈ K.filter fun x => Rem G 5 x, Rem G 5 u := fun u hu => (mem_filter.mp hu).2
  obtain ⟨r, hrR, hr5⟩ := clique_low_of_card hMG hRcl hRr (Subset.refl _) (by omega)
  intro x hx
  by_cases hxr : x = r
  · subst hxr
    exact hRr x hrR
  · exact rem_of_edge hMG.wf hMG.ncol (hRr r hrR) hr5.le (hK r (hRK hrR) x hx (Ne.symm hxr))
      (by simp) (by simp) hxr

/-! ### Step 10: colouring `E` -/

/-- Six removable vertices of `E`, every pair of which except `{w, z}` is an edge while `{w, z}`
is not, give a 5-colouring of `E`. -/
theorem b1_colour (hM : MHyp E) {K : Finset V} (hKc : K.card = 6) {w z : V} (hw : w ∈ K)
    (hz : z ∈ K) (hwz : w ≠ z) (hnE : ({w, z} : Finset V) ∉ E)
    (hpair : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} → ({u, v} : Finset V) ∈ E)
    (hKr : ∀ x ∈ K, Rem E 5 x) : HCol E 5 := by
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
  have hFr : ∀ f ∈ F, Rem E 5 f := fun f hf => hKr f ((hFmem f).mp hf).1
  have hdw := hM.deg6 w (hKr w hw)
  have hdz := hM.deg6 z (hKr z hz)
  -- the edges through `w` or `z` that avoid `F`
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
  obtain ⟨c₀, hc1, hc2⟩ := hKr w hw
  -- the colour of `w` and `z`
  obtain ⟨α, hα, hαn⟩ : ∃ α ∈ range 5, α ∉ X.image (fun g => c₀ (t g)) := by
    apply exists_mem_notMem_of_card_lt_card
    rw [card_range]
    exact lt_of_le_of_lt card_image_le (by omega)
  rw [mem_range] at hα
  -- the lists of the vertices of `F`
  obtain ⟨L, hLdef⟩ : ∃ L : V → Finset ℕ, ∀ f, L f = ((range 5).erase α) \
      ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g)) := ⟨_, fun _ => rfl⟩
  have hLc : ∀ f ∈ F, 9 ≤ (L f).card + hdeg E f := by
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
    have h4 := le_card_sdiff ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g))
      ((range 5).erase α)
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
        have := hM.deg6 u (hFr u (hK' hu))
        omega
      · obtain ⟨x, hx, hx5⟩ := clique_low_of_card hM hFcl hFr hK' (by omega)
        have := hone x hx
        have := hLc x (hK' hx)
        omega
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ f ∈ F, γ f < 5 ∧ γ f ≠ α ∧ ∀ g ∈ E, g ∩ K = {f} → c₀ (pick f g) ≠ γ f := by
    intro f hf
    have hmem := hγ1 f hf
    rw [hLdef f, mem_sdiff, mem_erase, mem_range] at hmem
    exact ⟨hmem.1.2, hmem.1.1, fun g hg hgK heq =>
      hmem.2 (mem_image.mpr ⟨g, mem_filter.mpr ⟨hg, hgK⟩, heq⟩)⟩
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
  refine ⟨col, fun v => ?_, fun g hg => ?_⟩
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

/-! ### The theorem -/

/-- **A-020 §2, many tails.**  If `E` has no ordinary six-clique and the matching theorem holds
for all hypergraphs with fewer vertices, the tails of an all-removable five-clique form at most
one vertex. -/
theorem tails_card_le_one (hM : MHyp E) (hK6 : ¬ HasK6 E) (IH : IHyp E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) :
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
    have hKrJ := b1_all_rem hMJ hKc hK hw (b1_rem_tail hM hQc hQr hwS)
    have hKr : ∀ x ∈ K, Rem E 5 x := fun x hx => b1_lift hM hQc hQ hQr (hKrJ x hx)
    exact hM.ncol (b1_colour hM hKc hw hz hwz hnE hother hKr)
  · refine hK6 ⟨K, hKc, fun u hu v hv huv => ?_⟩
    rcases b1_mem_J.mp (hK u hu v hv huv) with h' | h'
    · exact absurd ⟨u, hu, v, hv, huv, h'⟩ h
    · exact h'.1

end BK9.Hyper
