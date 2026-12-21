import Seven.FiveClique

/-! The singleton-tail case for a complete five-set. Based on BK9/FiveColours.lean. -/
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

/-! Two reductions at the same tail. Adapted from BK9/FiveColours.lean. -/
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
