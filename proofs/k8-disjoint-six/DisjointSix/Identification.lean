import DisjointSix.Selection

/-! ## Branch.Single -/

section
/-! The singleton-tail case for a complete five-set. Based on lean-a021/Hyper/CliqueSingle. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem b2_low (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V} (hS : tails E Q = {w}) {u : V} (hu : u ∈ Q)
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

theorem b2_inter_card (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {a : V} (ha : a ∈ Q) :
    (E.filter fun e => e ∩ Q = {a}).card ≤ 2 := by
  have hsub : (E.filter fun e => e ∩ Q = {a}) ⊆ qrest E Q a := by
    intro e he
    exact mem_qrest_of_inter (mem_filter.mp he).1 (mem_filter.mp he).2
  have h1 := card_le_card hsub
  have h2 := qrest_card hQ ha
  have h3 := hM.deg6 a (hQr a ha)
  omega

/-- **Options.**  If `a ∈ Q` is not joined to `w`, every colour is either excluded at `w` by one
of the edges through `w` avoiding `Q`, or served by an edge meeting `Q` only in `a`. -/
theorem b2_opts (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V} (hS : tails E Q = {w}) {a : V} (ha : a ∈ Q)
    (haw : ({a, w} : Finset V) ∉ E) :
    5 ≤ ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card +
      (E.filter fun e => e ∩ Q = {a}).card := by
  obtain ⟨c₀, h01, h02⟩ := clique_exists_col hM hQc hQr
  have hwT : w ∈ tails E Q := by
    rw [hS]
    exact mem_singleton_self w
  have hwQ : w ∉ Q := tails_notMem hwT
  have haw' : a ≠ w := fun h => hwQ (h ▸ ha)
  have hsub : range 5 ⊆
      (((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image fun g => c₀ (pick w g)) ∪
        ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g)) := by
    intro α hα
    rw [mem_union]
    by_contra hno
    obtain ⟨hbad, hserve⟩ := not_or.mp hno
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
    obtain ⟨d, -, hd1, hd2⟩ := tails_mono hM hQc (hM.patch hQ hQr (by omega)) hQr hc1 hc2
    have hdα : α = d := by
      rw [← hd1 w hwT, Function.update_self]
    obtain ⟨g, hg, hgQ, hall⟩ := hd2 a ha
    obtain ⟨h1, h2, h3⟩ := b2_pick2_spec hM.wf hg (mem_of_inter_eq hgQ) haw'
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

/-- What Part B needs about a vertex `a ∈ Q`. -/
structure b2_Cfg (E : Finset (Finset V)) (Q : Finset V) (w a : V) : Prop where
  hM : Hyp E
  hQc : Q.card = 5
  hQ : OClique E Q
  hQr : ∀ u ∈ Q, Rem E 5 u
  hwQ : w ∉ Q
  haQ : a ∈ Q
  low : ∃ u ∈ Q, ∀ g ∈ E, g ∩ Q = {u} → g = {u, w}
  high : ∀ g ∈ E, g ∩ Q = {a} → w ∉ g
  wh : High E w
  ah : High E a
  Dw3 : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card = 3

/-- **Part A.** -/
theorem b2_partA (hM : Hyp E) (hK6 : ¬ HasK6 E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V}
    (hS : tails E Q = {w}) :
    Rem E 5 w ∧ hdeg E w = 6 ∧ ∃ a b, a ≠ b ∧ hdeg E a = 6 ∧ hdeg E b = 6 ∧
      b2_Cfg E Q w a ∧ b2_Cfg E Q w b := by
  have hwT : w ∈ tails E Q := by
    rw [hS]
    exact mem_singleton_self w
  have hwQ : w ∉ Q := tails_notMem hwT
  have hwr : Rem E 5 w := tails_rem hM hQr hwT
  have hw6 : (E.filter fun e => w ∈ e).card ≤ 6 := hM.deg6 w hwr
  have h3 := clique_three_low hM hQc (hM.patch hQ hQr (by omega)) hQr
  -- the pairs from the low vertices to `w`
  have hLsub : ((Q.filter fun u => hdeg E u = 5).image fun u => ({u, w} : Finset V)) ⊆
      (E.filter fun e => w ∈ e).filter fun e => ¬ Disjoint e Q := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(b2_low hM hQc (hM.patch hQ hQr (by omega)) hQr hS huQ hu5).1, by simp⟩, ?_⟩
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
  have hDw : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card = 3 := by omega
  have hL3 : (Q.filter fun u => hdeg E u = 5).card = 3 := by omega
  have hw6' : hdeg E w = 6 := by
    show (E.filter fun e => w ∈ e).card = 6
    omega
  have hMeq := eq_of_subset_of_card_le hLsub (by
    rw [hLcard]
    omega)
  obtain ⟨u₀, hu₀⟩ : (Q.filter fun u => hdeg E u = 5).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨hu₀Q, hu₀5⟩ := mem_filter.mp hu₀
  have hcfg : ∀ h ∈ Q, ¬ hdeg E h = 5 → b2_Cfg E Q w h := by
    intro h hh hh5
    refine ⟨hM, hQc, hQ, hQr, hwQ, hh, ⟨u₀, hu₀Q, (b2_low hM hQc (hM.patch hQ hQr (by omega)) hQr hS hu₀Q hu₀5).2⟩,
      ?_, ⟨hwr,hw6'⟩, ⟨hQr h hh,(rem_deg hM (hQr h hh)).resolve_left hh5⟩, hDw⟩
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

section Reduce

variable {Q : Finset V} {w a : V}

theorem b2_J_disj (cfg : b2_Cfg E Q w a) {g : Finset V} (hg : g ∈ b2_J E Q w a) :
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

theorem b2_J_wf (cfg : b2_Cfg E Q w a) : WF (b2_J E Q w a) := by
  intro g hg
  rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
  · exact cfg.hM.wf g h.1
  · have hwe := cfg.high e he heQ
    rw [hge, card_insert_of_notMem (fun h => hwe (mem_erase.mp h).2),
      card_erase_of_mem (mem_of_inter_eq heQ)]
    have := cfg.hM.wf e he
    omega

/-- **Lifting.**  A 5-colouring of the edges of the reduced family avoiding `X ∌ w` gives a
5-colouring of the edges of `E` avoiding `X`. -/
theorem b2_lift (cfg : b2_Cfg E Q w a) {X : Finset V} (hwX : w ∉ X) {c : V → ℕ}
    (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ g ∈ b2_J E Q w a, Disjoint g X → ∃ x ∈ g, ∃ y ∈ g, c x ≠ c y) :
    HCol (E.filter fun e => Disjoint e X) 5 := by
  refine clique_extend cfg.hM cfg.hQc (cfg.hM.patch cfg.hQ cfg.hQr (by rw [cfg.hQc]; decide)) cfg.hQr (filter_subset _ _) hc1 ?_ ?_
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

theorem b2_J_ncol (cfg : b2_Cfg E Q w a) : ¬ HCol (b2_J E Q w a) 5 := by
  rintro ⟨c, hc1, hc2⟩
  have h := b2_lift cfg (X := ∅) (notMem_empty w) hc1 (fun g hg _ => hc2 g hg)
  refine cfg.hM.ncol (h.mono ?_)
  intro e he
  exact mem_filter.mpr ⟨he, disjoint_empty_right e⟩

theorem b2_J_rem (cfg : b2_Cfg E Q w a) {v : V} (hv : v ≠ w)
    (hr : Rem (b2_J E Q w a) 5 v) : Rem E 5 v := by
  obtain ⟨c, hc1, hc2⟩ := hr
  have h := b2_lift cfg (X := {v}) (fun h => hv (mem_singleton.mp h).symm) hc1
    (fun g hg hd => hc2 g (mem_del.mpr ⟨hg, disjoint_singleton_right.mp hd⟩))
  show HCol (del E v) 5
  refine h.mono ?_
  intro e he
  obtain ⟨heE, hve⟩ := mem_del.mp he
  exact mem_filter.mpr ⟨heE, disjoint_singleton_right.mpr hve⟩

theorem b2_J_rem_w (cfg : b2_Cfg E Q w a) : Rem (b2_J E Q w a) 5 w := by
  obtain ⟨c, hc1, hc2⟩ := clique_exists_col cfg.hM cfg.hQc cfg.hQr
  refine ⟨c, hc1, fun g hg => ?_⟩
  obtain ⟨hgJ, hwg⟩ := mem_del.mp hg
  obtain ⟨hgE, hgd⟩ := b2_J_now hgJ hwg
  exact hc2 g hgE hgd

theorem b2_J_deg_w (cfg : b2_Cfg E Q w a) : hdeg (b2_J E Q w a) w = 5 := by
  have h1 : 5 ≤ ((b2_J E Q w a).filter fun e => w ∈ e).card :=
    le_hdeg_of_rem (b2_J_wf cfg) (b2_J_ncol cfg) (b2_J_rem_w cfg)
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
  show ((b2_J E Q w a).filter fun e => w ∈ e).card = 5
  omega

theorem b2_J_deg_le (cfg : b2_Cfg E Q w a) {v : V} (hv : v ≠ w) :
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

theorem b2_source (cfg : b2_Cfg E Q w a) {k : V} (hkw : k ≠ w)
    (ed : ({w,k} : Finset V) ∈ b2_J E Q w a) :
    ({w,k} : Finset V) ∈ E ∨ ({a,k} : Finset V) ∈ E := by
  rcases b2_mem_J.mp ed with h | ⟨e, he, heQ, heq⟩
  · exact Or.inl h.1
  · right
    have hwe := cfg.high e he heQ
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

theorem b2_J_mhyp (cfg : b2_Cfg E Q w a) : Hyp (b2_J E Q w a) := by
  have hw5 := b2_J_deg_w cfg
  have key : ∀ v, Rem (b2_J E Q w a) 5 v → hdeg (b2_J E Q w a) v = 6 →
      v ≠ w ∧ Rem E 5 v ∧ hdeg E v = 6 := by
    intro v hr h6
    have hvw : v ≠ w := by
      intro h
      rw [h] at h6
      omega
    have hrE := b2_J_rem cfg hvw hr
    have h1 := b2_J_deg_le cfg hvw
    have h2 := cfg.hM.deg6 v hrE
    exact ⟨hvw, hrE, by omega⟩
  refine ⟨⟨b2_J_wf cfg, b2_J_ncol cfg, ⟨w, b2_J_rem_w cfg⟩, ?_⟩, ?_⟩
  · intro v hr
    by_cases hvw : v = w
    · rw [hvw, hw5]
      norm_num
    · have h1 := b2_J_deg_le cfg hvw
      have h2 := cfg.hM.deg6 v (b2_J_rem cfg hvw hr)
      omega
  · let J := b2_J E Q w a
    have hi (x : V) (h : High J x) : High E x := (key x h.1 h.2).2
    have nw (x : V) (h : High J x) : x ≠ w := (key x h.1 h.2).1
    have old (x y : V) (h : High J x) (k : High J y) (e : OAdj J x y) : OAdj E x y :=
      ⟨e.1,b2_J_pair e.2 (nw _ h) (nw _ k)⟩
    apply cfg.hM.chain.transfer hi old
    intro x y z t hx hy hz p q r s u v
    have i := old _ _ hx hy p
    have j := old _ _ hx hz q
    have k := old _ _ hy hz r
    by_cases htw : t = w
    · subst t
      have na (b : V) (hb : OAdj J w b) : b ≠ a := by
        rintro rfl
        exact disjoint_left.mp (b2_J_disj cfg hb.2) (by simp) cfg.haQ
      rcases b2_source cfg (nw _ hx) s.2 with e|e
      · exact cfg.hM.chain.two (hi _ hx) (hi _ hy) (hi _ hz) cfg.wh i j
          (OAdj.symm ⟨s.1,e⟩) r.1 (nw _ hy) (nw _ hz)
      · exact cfg.hM.chain.two (hi _ hx) (hi _ hy) (hi _ hz) cfg.ah i j
          (OAdj.symm ⟨(na x s).symm,e⟩) r.1 (na _ u) (na _ v)
    exact cfg.hM.chain.fan (hi _ hx) (hi _ hy) (hi _ hz) i j k
      ⟨s.1,b2_J_pair s.2 htw (nw _ hx)⟩ ⟨u.1,b2_J_pair u.2 htw (nw _ hy)⟩
      ⟨v.1,b2_J_pair v.2 htw (nw _ hz)⟩

theorem b2_J_verts (cfg : b2_Cfg E Q w a) :
    (verts (b2_J E Q w a)).card < (verts E).card := by
  have haV : a ∈ verts E := by
    apply hdeg_pos_iff.mp
    have := le_hdeg_of_rem cfg.hM.wf cfg.hM.ncol (cfg.hQr a cfg.haQ)
    omega
  have hwV : w ∈ verts E := by
    obtain ⟨g, hg⟩ : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).Nonempty := by
      rw [← card_pos, cfg.Dw3]
      norm_num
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

/-- **Part B.** -/
theorem b2_reduce (cfg : b2_Cfg E Q w a) (hK6 : ¬ HasK6 E) (IH : Ind E) :
    ∃ K : Finset V, K.card = 5 ∧ OClique E K ∧ (∀ k ∈ K, Rem E 5 k ∧ k ∉ Q ∧ k ≠ w) ∧
      (∀ y, y ∉ Q → ({w, y} : Finset V) ∈ E → y ∈ K) ∧
      ((K.filter fun y => ({w,y} : Finset V) ∈ E).card = 3) ∧
      ∀ k ∈ K, ({w, k} : Finset V) ∈ E ∨ ({a, k} : Finset V) ∈ E := by
  obtain ⟨K, hKc, hK⟩ := IH _ (b2_J_verts cfg) (b2_J_mhyp cfg)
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
    b2_star_eq hwK' hstar (by rw [b2_J_deg_w cfg, hK'c]) hg hwg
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
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ed,by simp⟩,b2_J_disj cfg (hstar k hk)⟩
    · intro hg
      obtain ⟨k,hk,e⟩ := hDw g hg
      subst g
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,(mem_filter.mp (mem_filter.mp hg).1).1⟩,rfl⟩
  have wy : w ∉ Y := fun h => hwK' (mem_filter.mp h).1
  have eq := congrArg card hY
  rw [b2_star_card wy,cfg.Dw3] at eq
  refine ⟨K.erase w, hK'c, ?_, ?_, ?_, eq, ?_⟩
  · intro u hu v hv huv
    exact b2_J_pair (hK u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv) (mem_erase.mp hu).1
      (mem_erase.mp hv).1
  · intro k hk
    have hkw := (mem_erase.mp hk).1
    refine ⟨b2_J_rem cfg hkw (rem_of_edge (b2_J_wf cfg) (b2_J_ncol cfg) (b2_J_rem_w cfg)
      (b2_J_deg_w cfg).le (hstar k hk) (by simp) (by simp) hkw), ?_, hkw⟩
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
  · exact fun k hk => b2_source cfg (mem_erase.mp hk).1 (hstar k hk)

end Reduce

end BK9.Branch

end

/-! ## Branch.Full -/

section
/-! Two reductions at the same tail. Adapted from lean-a021/Hyper/CliqueSingle. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem tails_single_false (hM : Hyp E) (hK6 : ¬ HasK6 E) (IH : Ind E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V}
    (hS : tails E Q = {w}) : False := by
  obtain ⟨hwr, hw6, a, b, hab, ha6, hb6, cfga, cfgb⟩ := b2_partA hM hK6 hQc hQ hQr hS
  obtain ⟨K₁, hK₁c, hK₁, hK₁r, -, s, hK₁a⟩ := b2_reduce cfga hK6 IH
  obtain ⟨K₂, hK₂c, hK₂, hK₂r, hK₂Y, t, hK₂b⟩ := b2_reduce cfgb hK6 IH
  obtain ⟨y₁,y₂,y₃,m,n,o,u,v,r⟩ := two_lt_card_iff.mp (show
    2 < (K₁.filter fun y => ({w,y} : Finset V) ∈ E).card by omega)
  simp only [mem_filter] at m n o
  have hy : ∃ y ∈ K₁, ({w, y} : Finset V) ∈ E ∧ hdeg E y = 5 := by
    by_contra h
    have hh (i) (l : i ∈ K₁ ∧ ({w,i} : Finset V) ∈ E) : High E i ∧ OAdj E w i :=
      ⟨⟨(hK₁r i l.1).1,(rem_deg hM (hK₁r i l.1).1).resolve_left
       (fun f => h ⟨i,l.1,l.2,f⟩)⟩,(hK₁r i l.1).2.2.symm,l.2⟩
    exact hM.chain.two ⟨hwr,hw6⟩ (hh _ m).1 (hh _ n).1 (hh _ o).1
      (hh _ m).2 (hh _ n).2 (hh _ o).2 u v r
  have haQ := cfga.haQ
  have hbQ := cfgb.haQ
  obtain ⟨y, hy, hwy, hy5⟩ := hy
  have hyQ := (hK₁r y hy).2.1
  have hyw := (hK₁r y hy).2.2
  have hyK₂ : y ∈ K₂ := hK₂Y y hyQ hwy
  have high (z : V) (hz : z ∈ K₂) (hwz : ({w,z} : Finset V) ∉ E) :
      High E z ∧ OAdj E z a ∧ OAdj E z b := by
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
    obtain ⟨k, hk, hkeq⟩ := b2_star_eq hSy hSE (by rw [hSc, hy5]) hyz (by simp)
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
    have h6' := hM.deg6 z (hK₂r z hz).1
    have hz6 : hdeg E z = 6 := by omega
    exact ⟨⟨(hK₂r z hz).1,hz6⟩,⟨hza,hza'⟩,hzb,hzb'⟩
  have sum := card_filter_add_card_filter_not (s := K₂) (fun y => ({w,y} : Finset V) ∈ E)
  obtain ⟨z,hz,q,hq,ne⟩ := one_lt_card.mp (show
    1 < (K₂.filter fun y => ({w,y} : Finset V) ∉ E).card by omega)
  simp only [mem_filter] at hz hq
  obtain ⟨zh,za,zb⟩ := high _ hz.1 hz.2
  obtain ⟨_,qa,qb⟩ := high _ hq.1 hq.2
  exact hM.chain.fan zh ⟨hQr _ haQ,ha6⟩ ⟨hQr _ hbQ,hb6⟩ za zb
    ⟨hab,hQ _ haQ _ hbQ hab⟩ ⟨ne.symm,hK₂ _ hq.1 _ hz.1 ne.symm⟩ qa qb

theorem singleton (hM : Hyp E) (hK6 : ¬ HasK6 E) (IH : Ind E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : Patch E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) :
    ∃ w, tails E Q = {w} := by
  apply card_eq_one.mp
  have p := tails_card_le_one hM hK6 IH hQc hQ hQr
  have q := card_pos.mpr (tails_nonempty hM hQc hQ hQr)
  omega

theorem no_five (hM : Hyp E) (hK6 : ¬ HasK6 E) (IH : Ind E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) : False := by
  obtain ⟨_,eq⟩ := singleton hM hK6 IH hQc (hM.patch hQ hQr (by omega)) hQr
  exact tails_single_false hM hK6 IH hQc hQ hQr eq

end BK9.Branch

end

/-! ## Branch.Fill -/

section
/-! Filling a triangle after its common neighbours have received repeated colours. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem fill (hM : Hyp E) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E)
    {Q P : Finset V} (sz : Q.card = 3) (dj : Disjoint Q P)
    (adj : ∀ u ∈ Q, ∀ v ∈ Q ∪ P, u ≠ v → ({u,v} : Finset V) ∈ E)
    (rem : ∀ u ∈ Q, Rem E 5 u) (low : ∃ u ∈ Q, hdeg E u = 5)
    {c : V → ℕ} (hc1 : ∀ v, c v < 5) (rep : (P.image c).card < P.card)
    (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    HCol E₁ 5 := by
  have bound (u) (hu : u ∈ Q) : 8 ≤ (range 5 \ blockedAt E₁ Q c u).card + hdeg E u := by
    have sub : blockedAt E₁ Q c u ⊆ range 5 := fun d hd => mem_range.mpr (mem_blockedAt.mp hd).1
    have l := card_sdiff_add_card_eq_card sub
    rw [card_range] at l
    have h : blockedAt E₁ Q c u ⊆ P.image c ∪ ((qrest E (Q ∪ P) u).image fun e => c (pick u e)) := by
      intro d hd
      obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAt.mp hd
      by_cases t : Disjoint e P
      · apply mem_union_right
        obtain ⟨hp1,hp2⟩ := pick_spec (hM.wf _ (h₁ he)) (mem_of_inter_eq heQ)
        refine mem_image.mpr ⟨e,mem_qrest_of_inter (h₁ he) ?_,hall _ hp1 hp2⟩
        rw [inter_union_distrib_left,heQ,disjoint_iff_inter_eq_empty.mp t,union_empty]
      · obtain ⟨v,m,n⟩ := not_disjoint_iff.mp t
        exact mem_union_left _ (mem_image.mpr ⟨v,n,hall v m (fun e => disjoint_left.mp dj hu (e ▸ n))⟩)
    have a := (card_le_card h).trans (card_union_le _ _)
    have b := card_image_le (s := qrest E (Q ∪ P) u) (f := fun e => c (pick u e))
    have d := rest_card (mem_union_left P hu) (adj u hu)
    rw [card_union_of_disjoint dj] at d
    omega
  have hall : ∀ K' ⊆ Q, K'.card ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := by
    intro K hK
    have hle := card_le_card hK
    have one (u) (hu : u ∈ K) := (bound _ (hK hu)).trans (Nat.add_le_add_right
      (card_le_card (subset_biUnion_of_mem (fun u => range 5 \ blockedAt E₁ Q c u) hu)) _)
    by_cases e : Q.card ≤ K.card
    · obtain ⟨u,m,n⟩ := low
      have := one u (by rw [eq_of_subset_of_card_le hK e]; exact m)
      omega
    rcases K.eq_empty_or_nonempty with rfl|⟨u,hu⟩
    · simp
    have := one _ hu
    have := hM.deg6 _ (rem u (hK hu))
    omega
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

end BK9.Branch

end

/-! ## Branch.Triple -/

section
/-! Three independent terminals. Charge each external edge to one outside colour, even when it meets two terminals. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

theorem triple (hM : Hyp E) (sz : T.card = 3) (ps : P.card = 3) (dj : Disjoint T P)
    (adj : ∀ u ∈ T, ∀ v ∈ T ∪ P, u ≠ v → ({u,v} : Finset V) ∈ E)
    (rem : ∀ u ∈ T, Rem E 5 u ∧ hdeg E u = 5) (rp : ∀ u ∈ P, Rem E 5 u)
    (ind : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ({u,v} : Finset V) ∉ E) : False := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨c,hc,ok⟩ := (rem _ ht).1
  let f (e : Finset V) := if h : (e \ P).Nonempty then h.choose else t
  let A (u) := E.filter fun e => u ∈ e ∧ Disjoint e T
  let L (u) := range 5 \ (A u).image fun e => c (f e)
  have size (u) (hu : u ∈ P) : 2 ≤ (L u).card := by
    have h := card_avoid_add_le (disjoint_right.mp dj hu) (E := E) (by
      intro l hl
      rw [pair_comm]
      exact adj l hl u (mem_union_right _ hu) (fun eq => disjoint_right.mp dj hu (eq ▸ hl)))
    have a : (A u).card ≤ 3 := by
      have := hM.deg6 _ (rp _ hu)
      unfold A
      omega
    have b := card_sdiff_add_card_inter (range 5) ((A u).image fun e => c (f e))
    rw [card_range] at b
    have d : (range 5 ∩ ((A u).image fun e => c (f e))).card ≤ (A u).card :=
      (card_le_card inter_subset_right).trans card_image_le
    unfold L
    omega
  have share : ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ∃ z ∈ L a, z ∈ L b := by
    by_contra no
    have d : (P : Set V).PairwiseDisjoint L := by
      intro a ha b hb ab
      exact disjoint_left.mpr fun z hz hz' => no ⟨a,ha,b,hb,ab,z,hz,hz'⟩
    have s : P.biUnion L ⊆ range 5 := by
      intro z hz
      obtain ⟨u,_,m⟩ := mem_biUnion.mp hz
      exact (mem_sdiff.mp m).1
    have l := card_le_card s
    rw [card_biUnion d,card_range] at l
    have k := sum_le_sum size
    simp [ps] at k
    omega
  obtain ⟨a,ha,b,hb,ab,z,za,zb⟩ := share
  obtain ⟨r,hr,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < P.card by rw [card_pair ab,ps]; decide)
  obtain ⟨d,dr,dz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z} : Finset ℕ).card < (L r).card by rw [card_singleton]; exact size _ hr)
  have peq : P = {r,a,b} := by
    refine (eq_of_subset_of_card_le (insert_subset hr (insert_subset ha (singleton_subset_iff.mpr hb))) ?_).symm
    rw [card_insert_of_notMem ne, card_pair ab,ps]
  let g (i : V) := if i = r then d else if i ∈ P then z else c i
  have gr : g r = d := by simp [g]
  have ga : g a = z := by simp [g,ha,show a ≠ r from fun e => ne (by rw [← e]; simp)]
  have gb : g b = z := by simp [g,hb,show b ≠ r from fun e => ne (by rw [← e]; simp)]
  have out (u) (hu : u ∉ P) : g u = c u := by
    simp [g,hu,show u ≠ r from fun e => hu (e ▸ hr)]
  have inside (u) (hu : u ∈ P) : g u ∈ L u := by
    rw [peq,mem_insert,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · rwa [gr]
    · rwa [ga]
    · rwa [gb]
  apply hM.ncol
  refine fill hM Subset.rfl sz dj adj (fun u m => (rem u m).1) ⟨t,ht,(rem t ht).2⟩
    (c := g) ?_ ?_ ?_
  · intro u
    by_cases m : u ∈ P
    · exact mem_range.mp (mem_sdiff.mp (inside u m)).1
    rw [out u m]
    exact hc u
  · have s : P.image g ⊆ {d,z} := by
      intro i hi
      obtain ⟨u,m,rfl⟩ := mem_image.mp hi
      rw [peq,mem_insert,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl <;> simp [gr,ga,gb]
    exact lt_of_le_of_lt ((card_le_card s).trans card_le_two) (by omega)
  intro e he hd
  by_cases n : Disjoint e P
  · obtain ⟨i,im,j,jm,ij⟩ := ok e (mem_del.mpr ⟨he,fun m => disjoint_left.mp hd m ht⟩)
    exact ⟨i,im,j,jm,by rwa [out i (disjoint_left.mp n im),out j (disjoint_left.mp n jm)]⟩
  obtain ⟨u,ue,up⟩ := not_disjoint_iff.mp n
  by_cases n : (e \ P).Nonempty
  · have m : f e ∈ e \ P := by simp only [f,dite_eq_left n]; exact n.choose_spec
    refine ⟨u,ue,f e,(mem_sdiff.mp m).1,?_⟩
    rw [out _ (mem_sdiff.mp m).2]
    exact fun eq => (mem_sdiff.mp (inside u up)).2
      (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,ue,hd⟩,eq.symm⟩)
  have s : e ⊆ P := fun i m => by
    by_contra l
    exact n ⟨i,mem_sdiff.mpr ⟨m,l⟩⟩
  have k := hM.wf _ he
  by_cases v : e.card = 2
  · obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp v
    exact False.elim <| ind i (s (by simp)) j (s (by simp)) ij he
  have eq := eq_of_subset_of_card_le s (by omega)
  subst e
  exact ⟨r,hr,a,ha,by rw [gr,ga]; exact fun e => dz (mem_singleton.mpr e)⟩

end BK9.Branch

end

/-! ## Branch.Fork -/

section
/-! A triangle with two high common neighbours. Reduction to a path through a high member of the triangle. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

theorem no_pair (hM : Hyp E) (nk : ¬ HasK6 E) (ih : Ind E) (sz : T.card = 3)
    (cl : OClique E T) (r : ∀ u ∈ T, Rem E 5 u)
    (rx : Rem E 5 x) (ry : Rem E 5 y)
    (ex : ∀ u ∈ T, OAdj E u x) (ey : ∀ u ∈ T, OAdj E u y) (xy : OAdj E x y) : False := by
  have nx : x ∉ T := fun m => (ex _ m).1 rfl
  have ny : y ∉ T := fun m => (ey _ m).1 rfl
  apply no_five hM nk ih (Q := insert x (insert y T))
  · rw [card_insert_of_notMem (by simp [nx,xy.1]),card_insert_of_notMem ny,sz]
  · intro u hu v hv ne
    simp only [mem_insert] at hu hv
    rcases hu with rfl|rfl|hu <;> rcases hv with rfl|rfl|hv
    · exact False.elim (ne rfl)
    · exact xy.2
    · exact (ex _ hv).symm.2
    · exact xy.symm.2
    · exact False.elim (ne rfl)
    · exact (ey _ hv).symm.2
    · exact (ex _ hu).2
    · exact (ey _ hu).2
    · exact cl u hu v hv ne
  · intro u hu
    simp only [mem_insert] at hu
    rcases hu with rfl|rfl|hu
    · exact rx
    · exact ry
    · exact r _ hu

structure Fork (E : Finset (Finset V)) (T : Finset V) (x y : V) : Prop where
  M : Hyp E
  nk : ¬ HasK6 E
  ih : Ind E
  sz : T.card = 3
  cl : OClique E T
  rem : ∀ u ∈ T, Rem E 5 u
  hx : High E x
  hy : High E y
  ex : ∀ u ∈ T, OAdj E u x
  ey : ∀ u ∈ T, OAdj E u y
  ne : x ≠ y

namespace Fork
variable (f : Fork E T x y)
include f

theorem nx : x ∉ T := fun m => (f.ex _ m).1 rfl
theorem ny : y ∉ T := fun m => (f.ey _ m).1 rfl
theorem miss : ({x,y} : Finset V) ∉ E := fun ed =>
  no_pair f.M f.nk f.ih f.sz f.cl f.rem f.hx.1 f.hy.1 f.ex f.ey ⟨f.ne,ed⟩

theorem low : ∃ u ∈ T, hdeg E u = 5 := by
  by_contra h
  obtain ⟨a,b,c,ma,mb,mc,ab,ac,bc⟩ := two_lt_card_iff.mp (show 2 < T.card by rw [f.sz]; decide)
  have hh (u) (m : u ∈ T) : High E u := ⟨f.rem _ m,(rem_deg f.M (f.rem _ m)).resolve_left
    (fun d => h ⟨u,m,d⟩)⟩
  exact f.M.chain.two f.hx (hh _ ma) (hh _ mb) (hh _ mc) (f.ex _ ma).symm
    (f.ex _ mb).symm (f.ex _ mc).symm ab ac bc

theorem high : ∃ h ∈ T, High E h := by
  by_contra none
  have lo (u) (m : u ∈ T) : hdeg E u = 5 :=
    (rem_deg f.M (f.rem _ m)).resolve_right fun l => none ⟨u,m,f.rem _ m,l⟩
  let Q := insert x (insert y T)
  have sz : Q.card = 5 := by
    unfold Q
    rw [card_insert_of_notMem (by simp [f.nx,f.ne]),card_insert_of_notMem f.ny,f.sz]
  have rt (u) (m : u ∈ T) : u ∈ Q := mem_insert_of_mem (mem_insert_of_mem m)
  have rem (u) (m : u ∈ Q) : Rem E 5 u := by
    simp only [Q,mem_insert] at m
    rcases m with rfl|rfl|m
    · exact f.hx.1
    · exact f.hy.1
    · exact f.rem _ m
  have p : Patch E Q := by
    constructor
    · refine (card_le_card (t := {x,y}) ?_).trans card_le_two
      intro u m
      simp only [mem_filter,Q,mem_insert] at m
      rcases m with ⟨rfl|rfl|m,d⟩
      · simp
      · simp
      · have := lo _ m
        omega
    · intro u m l v n ne
      have t : u ∈ T := by
        simp only [Q,mem_insert] at m
        rcases m with rfl|rfl|m
        · have := f.hx.2
          omega
        · have := f.hy.2
          omega
        exact m
      simp only [Q,mem_insert] at n
      rcases n with rfl|rfl|n
      · exact (f.ex _ t).2
      · exact (f.ey _ t).2
      exact f.cl _ t _ n ne
  obtain ⟨w,e⟩ := Branch.singleton f.M f.nk f.ih sz p rem
  have wt : w ∈ tails E Q := by rw [e]; simp
  have wn := tails_notMem wt
  have wr := tails_rem f.M rem wt
  have we (u) (m : u ∈ T) : OAdj E u w :=
    ⟨fun eq => wn (eq ▸ rt u m),(b2_low f.M sz p rem e (rt u m) (lo u m)).1⟩
  let P := insert w ({x,y} : Finset V)
  have wn' : w ∉ ({x,y} : Finset V) := by
    simp only [Q,mem_insert,not_or] at wn
    simp [wn.1,wn.2.1]
  have info (v) (n : v ∈ P) : Rem E 5 v ∧ ∀ u ∈ T, OAdj E u v := by
    simp only [P,mem_insert,mem_singleton] at n
    rcases n with rfl|rfl|rfl
    · exact ⟨wr,we⟩
    · exact ⟨f.hx.1,f.ex⟩
    exact ⟨f.hy.1,f.ey⟩
  apply triple f.M f.sz (P := P) (by unfold P; rw [card_insert_of_notMem wn',card_pair f.ne])
    _ _ (fun u m => ⟨f.rem _ m,lo _ m⟩) (fun v n => (info _ n).1)
  · intro u m v n uv ed
    exact no_pair f.M f.nk f.ih f.sz f.cl f.rem (info _ m).1 (info _ n).1
      (info _ m).2 (info _ n).2 ⟨uv,ed⟩
  · exact disjoint_left.mpr fun u m n => ((info _ n).2 u m).1 rfl
  · intro u m v n uv
    rcases mem_union.mp n with a|a
    · exact f.cl _ m _ a uv
    exact ((info _ a).2 _ m).2

end Fork
end BK9.Branch

end

/-! ## Branch.Merge -/

section
/-! Delete the triangle and identify its two common neighbours. The ident and sig facts are from A-021. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

namespace Fork
variable (f : Fork E T x y) {a b c w : V}
include f
local notation "J" => ident E T x y

theorem valid : WF J := by
  intro g hg
  obtain ⟨e,he,_,rfl⟩ := mem_ident.mp hg
  by_cases d : x ∈ e ∧ y ∈ e
  · by_contra! s
    have t : e ⊆ {x,y} := by
      intro u hu
      by_cases m : u = y
      · simp [m]
      have l : u ∈ sig x y e := by
        rw [sig_of_mem d.2]
        exact mem_insert_of_mem (mem_erase.mpr ⟨m,hu⟩)
      exact mem_insert.mpr (Or.inl (card_le_one.mp (by omega : (sig x y e).card ≤ 1)
        _ l _ (p_mem_sig.mpr (Or.inl d.1))))
    have eq := eq_of_subset_of_card_le t (by rw [card_pair f.ne]; exact f.M.wf e he)
    exact f.miss (eq ▸ he)
  rw [card_sig d]
  exact f.M.wf e he

theorem lift {F : Finset (Finset V)} (sub : F ⊆ E) {g : V → ℕ} (lt : ∀ v, g v < 5)
    (ok : ∀ e ∈ F, Disjoint e T → ∃ u ∈ sig x y e, ∃ v ∈ sig x y e, g u ≠ g v) :
    HCol F 5 := by
  let d (i) := if i = y then g x else g i
  refine fill f.M sub f.sz (P := {x,y}) ?_ ?_ f.rem f.low (c := d) ?_ ?_ ?_
  · exact disjoint_right.mpr fun u m => by
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl | rfl
      · exact f.nx
      exact f.ny
  · intro u m v n ne
    simp only [mem_union,mem_insert,mem_singleton] at n
    rcases n with n|rfl|rfl
    · exact f.cl _ m _ n ne
    · exact (f.ex _ m).2
    exact (f.ey _ m).2
  · intro i
    unfold d
    split <;> apply lt
  · rw [card_pair f.ne]
    simp [d,f.ne]
  · intro e he hd
    have back (i) (m : i ∈ sig x y e) : ∃ j ∈ e, d j = g i := by
      by_cases n : y ∈ e
      · rw [sig_of_mem n] at m
        rcases mem_insert.mp m with rfl|m
        · exact ⟨y,n,by simp [d]⟩
        exact ⟨i,(mem_erase.mp m).2,by simp [d,(mem_erase.mp m).1]⟩
      rw [sig_of_notMem n] at m
      exact ⟨i,m,by simp [d,show i ≠ y from fun h => n (h ▸ m)]⟩
    obtain ⟨u,hu,v,hv,l⟩ := ok e he hd
    obtain ⟨a,ha,ia⟩ := back _ hu
    obtain ⟨b,hb,ib⟩ := back _ hv
    exact ⟨a,ha,b,hb,by rwa [ia,ib]⟩

theorem noncol : ¬ HCol J 5 := by
  rintro ⟨g,lt,ok⟩
  exact f.M.ncol (f.lift Subset.rfl lt fun _ he hd => ok _ (sig_mem_ident he hd))

theorem rx : Rem J 5 x := by
  obtain ⟨u,m,_⟩ := f.low
  apply (f.rem u m).mono
  intro e he
  obtain ⟨p,q⟩ := mem_del.mp he
  obtain ⟨a,b,_⟩ := mem_of_mem_ident p q
  exact mem_del.mpr ⟨a,fun h => disjoint_left.mp b h m⟩

theorem back (r : Rem J 5 w) (n : w ≠ x) : Rem E 5 w ∧ w ∉ T ∧ w ≠ y := by
  have l := le_hdeg_of_rem f.valid f.noncol r
  obtain ⟨e,m,u⟩ := mem_verts.mp (hdeg_pos_iff.mp (show 0 < hdeg J w by omega))
  obtain ⟨a,b⟩ := notMem_of_mem_ident f.nx f.ne m u
  refine ⟨?_,a,b⟩
  obtain ⟨g,lt,ok⟩ := r
  refine f.lift (filter_subset _ _) lt fun e he d => ?_
  obtain ⟨k,s⟩ := mem_del.mp he
  exact ok _ (mem_del.mpr ⟨sig_mem_ident k d,fun h => s ((mem_sig_of_ne n b).mp h)⟩)

theorem hi (r : High J w) : High E w := by
  by_cases n : w = x
  · subst w
    exact f.hx
  obtain ⟨p,_,q⟩ := f.back r.1 n
  have a := hdeg_ident_le (E := E) (L := T) n q
  have b := f.M.deg6 _ p
  have := r.2
  exact ⟨p,by omega⟩

theorem smaller : (verts J).card < (verts E).card := by
  obtain ⟨t,ht,_⟩ := f.low
  have e := (f.ex _ ht).2
  have tx : t ∈ verts E := mem_verts.mpr ⟨_,e,by simp⟩
  refine lt_of_le_of_lt (card_le_card ?_) (card_erase_lt_of_mem tx)
  intro v hv
  obtain ⟨g,m,n⟩ := mem_verts.mp hv
  refine mem_erase.mpr ⟨fun eq => (notMem_of_mem_ident f.nx f.ne m n).1 (eq ▸ ht),?_⟩
  obtain ⟨u,k,_,rfl⟩ := mem_ident.mp m
  rcases mem_insert.mp (sig_subset n) with rfl|a
  · exact mem_verts.mpr ⟨_,e,by simp⟩
  exact mem_verts.mpr ⟨_,k,a⟩

def extAt (E : Finset (Finset V)) (T : Finset V) (x : V) :=
  E.filter fun e => x ∈ e ∧ Disjoint e T

theorem charge : hdeg J x + (extAt E T x ∩ extAt E T y).card ≤ 6 := by
  have p := card_avoid_add_le f.nx (fun _ l => (f.ex _ l).symm.2)
  have q := card_avoid_add_le f.ny (fun _ l => (f.ey _ l).symm.2)
  rw [f.sz,f.hx.2] at p
  rw [f.sz,f.hy.2] at q
  have s : ((J).filter fun e => x ∈ e) ⊆ (extAt E T x ∪ extAt E T y).image (sig x y) := by
    intro e he
    obtain ⟨m,n⟩ := mem_filter.mp he
    obtain ⟨a,b,d,rfl⟩ := mem_ident.mp m
    refine mem_image.mpr ⟨a,?_,rfl⟩
    rcases p_mem_sig.mp n with u|u
    · exact mem_union_left _ (mem_filter.mpr ⟨b,u,d⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨b,u,d⟩)
  have := (card_le_card s).trans card_image_le
  have := card_union_add_card_inter (extAt E T x) (extAt E T y)
  unfold extAt at *
  unfold hdeg
  omega

theorem bound : Bound J := by
  refine ⟨f.valid,f.noncol,⟨x,f.rx⟩,?_⟩
  intro w r
  by_cases n : w = x
  · subst w
    exact le_trans (Nat.le_add_right _ _) f.charge
  obtain ⟨m,_,p⟩ := f.back r n
  exact (hdeg_ident_le n p).trans (f.M.deg6 _ m)

end Fork
end BK9.Branch

end

/-! ## Branch.Side -/

section
/-! High neighbours of the identified vertex and the two ends that can supply them. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

namespace Fork
variable (f : Fork E T x y) {a b c w : V}
include f
local notation "J" => ident E T x y

omit f in
theorem old (na : a ≠ x) (nb : b ≠ x) (e : OAdj J a b) : OAdj E a b :=
  ⟨e.1,(mem_of_mem_ident e.2 (by simp [na.symm,nb.symm])).1⟩

def Side (E : Finset (Finset V)) (x y w : V) := OAdj E x w ∨ OAdj E y w

theorem origin (e : OAdj J x w) : Side E x y w ∨
    ∃ g ∈ extAt E T x ∩ extAt E T y, sig x y g = {x,w} := by
  obtain ⟨g,m,d,eq⟩ := mem_ident.mp e.2
  by_cases n : y ∈ g
  · by_cases l : x ∈ g
    · exact Or.inr ⟨g,mem_inter.mpr ⟨mem_filter.mpr ⟨m,l,d⟩,mem_filter.mpr ⟨m,n,d⟩⟩,eq⟩
    have t := eq_pair_of_sig n l e.1.symm eq
    rw [t] at m
    exact Or.inl (Or.inr ⟨ne_of_pair_mem f.M.wf m,m⟩)
  rw [sig_of_notMem n] at eq
  exact Or.inl (Or.inl ⟨e.1,eq ▸ m⟩)

theorem side (r : High J x) (e : OAdj J x w) : Side E x y w := by
  rcases f.origin e with t|⟨g,m,_⟩
  · exact t
  have := card_pos.mpr (show (extAt E T x ∩ extAt E T y).Nonempty from ⟨g,m⟩)
  have := f.charge
  have := r.2
  omega

theorem eitherSide (p : OAdj J x a) (q : OAdj J x b) (n : a ≠ b) :
    Side E x y a ∨ Side E x y b := by
  rcases f.origin p with t|⟨g,m,k⟩
  · exact Or.inl t
  rcases f.origin q with t|⟨e,s,l⟩
  · exact Or.inr t
  have d := f.charge
  have := le_hdeg_of_rem f.valid f.noncol f.rx
  have eq := card_le_one.mp (by omega : (extAt E T x ∩ extAt E T y).card ≤ 1) g m e s
  subst g
  exact False.elim (n (b2_pair_inj p.1.symm (k.symm.trans l)))

theorem unique (ra : High J a) (rb : High J b) (na : a ≠ x) (nb : b ≠ x) (n : a ≠ b) :
    (OAdj E x a → OAdj E x b → False) ∧ (OAdj E y a → OAdj E y b → False) := by
  obtain ⟨h,m,hh⟩ := f.high
  have ha : h ≠ a := fun e => (f.back ra.1 na).2.1 (e ▸ m)
  have hb : h ≠ b := fun e => (f.back rb.1 nb).2.1 (e ▸ m)
  exact ⟨fun p q => f.M.chain.two f.hx hh (f.hi ra) (f.hi rb) (f.ex _ m).symm p q ha hb n,
    fun p q => f.M.chain.two f.hy hh (f.hi ra) (f.hi rb) (f.ey _ m).symm p q ha hb n⟩

theorem split (r : High J x) (ra : High J a) (rb : High J b)
    (p : OAdj J x a) (q : OAdj J x b) (n : a ≠ b) :
    (OAdj E x a ∧ OAdj E y b) ∨ (OAdj E x b ∧ OAdj E y a) := by
  have l := f.unique ra rb p.1.symm q.1.symm n
  rcases f.side r p with i|i <;> rcases f.side r q with j|j
  · exact False.elim (l.1 i j)
  · exact Or.inl ⟨i,j⟩
  · exact Or.inr ⟨j,i⟩
  exact False.elim (l.2 i j)

theorem twoX (r : High J x) (ra : High J a) (rb : High J b) (rc : High J c)
    (p : OAdj J x a) (q : OAdj J x b) (s : OAdj J x c) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : False := by
  have u := f.unique ra rc p.1.symm s.1.symm ac
  have v := f.unique rb rc q.1.symm s.1.symm bc
  rcases f.split r ra rb p q ab with ⟨i,j⟩|⟨i,j⟩ <;> rcases f.side r s with k|k
  · exact u.1 i k
  · exact v.2 j k
  · exact v.1 i k
  exact u.2 j k

theorem noThird (ra : High J a) (rb : High J b) (rc : High J c)
    (na : a ≠ x) (nb : b ≠ x) (nc : c ≠ x) (p : OAdj J a b) (q : OAdj J a c)
    (bc : b ≠ c) (s : Side E x y a) : False := by
  have i := old na nb p
  have j := old na nc q
  rcases s with l|l
  · exact f.M.chain.two (f.hi ra) (f.hi rb) (f.hi rc) f.hx i j l.symm bc nb nc
  exact f.M.chain.two (f.hi ra) (f.hi rb) (f.hi rc) f.hy i j l.symm bc
    (f.back rb.1 nb).2.2 (f.back rc.1 nc).2.2

theorem two (rw : High J w) (ra : High J a) (rb : High J b) (rc : High J c)
    (p : OAdj J w a) (q : OAdj J w b) (s : OAdj J w c) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : False := by
  by_cases n : w = x
  · subst w
    exact f.twoX rw ra rb rc p q s ab ac bc
  by_cases u : a = x
  · subst a
    exact f.noThird rw rb rc n ab.symm ac.symm q s bc (f.side ra p.symm)
  by_cases v : b = x
  · subst b
    exact f.noThird rw ra rc n ab bc.symm p s ac (f.side rb q.symm)
  by_cases t : c = x
  · subst c
    exact f.noThird rw ra rb n ac bc p q ab (f.side rc s.symm)
  exact f.M.chain.two (f.hi rw) (f.hi ra) (f.hi rb) (f.hi rc)
    (old n u p) (old n v q) (old n t s) ab ac bc

end Fork
end BK9.Branch

end
