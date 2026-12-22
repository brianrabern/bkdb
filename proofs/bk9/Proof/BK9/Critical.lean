import BK9.Basic

/-!
# Critical sets: extending colourings from lists, and low vertices

`extend_lists`: a `k`-colouring of `H \ D` extends to `H` as soon as `D` can be coloured from the
lists left over.  For a critical `H` this gives the minimum degree bound, and shows that the
vertices of degree exactly `k` ("low" vertices) induce neither a diamond nor a six-cycle.  These
are the two consequences of Gallai's low-vertex theorem used in finding 12; they are proved here
directly, so Gallai's theorem is not quoted.
-/

open Finset

namespace BK9

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `D` can be coloured properly from the lists `L`. -/
def ListCol (G : SimpleGraph V) (D : Finset V) (L : V → Finset ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ D, c v ∈ L v) ∧ ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → c u ≠ c v

/-- If `G[H \ D]` is `k`-colourable and every list assignment on `D` with
`|L v| + deg_{H \ D}(v) ≥ k` admits a colouring, then `G[H]` is `k`-colourable. -/
theorem extend_lists {H D : Finset V} {k : ℕ} (hc : ColOn G (H \ D) k)
    (hL : ∀ L : V → Finset ℕ, (∀ v ∈ D, k ≤ (L v).card + degIn G (H \ D) v) → ListCol G D L) :
    ColOn G H k := by
  obtain ⟨c, hk, hc⟩ := hc
  let L : V → Finset ℕ := fun v => range k \ (anchors G (H \ D) v).image c
  obtain ⟨d, hdL, hd⟩ := hL L (by
    intro v _
    have h1 : (range k).card - ((anchors G (H \ D) v).image c).card ≤ (L v).card :=
      le_card_sdiff _ _
    have h2 : ((anchors G (H \ D) v).image c).card ≤ degIn G (H \ D) v := card_image_le
    rw [card_range] at h1
    omega)
  have cross : ∀ u ∈ D, ∀ v ∈ H, v ∉ D → G.Adj u v → d u ≠ c v := by
    intro u hu v hv hvD huv heq
    have := (mem_sdiff.mp (hdL u hu)).2
    exact this (mem_image.mpr ⟨v, mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hv, hvD⟩, huv⟩, heq.symm⟩)
  refine ⟨fun v => if v ∈ D then d v else c v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ D
    · simp only [h, ite_true]
      exact mem_range.mp (mem_sdiff.mp (hdL v h)).1
    · simp only [h, ite_false]
      exact hk v (mem_sdiff.mpr ⟨hv, h⟩)
  · intro u hu v hv huv
    by_cases h1 : u ∈ D <;> by_cases h2 : v ∈ D <;> simp only [h1, h2, ite_true, ite_false]
    · exact hd u h1 v h2 huv
    · exact cross u h1 v hv h2 huv
    · exact (cross v h2 u hu h1 huv.symm).symm
    · exact hc u (mem_sdiff.mpr ⟨hu, h1⟩) v (mem_sdiff.mpr ⟨hv, h2⟩) huv

/-- No nonempty subset `D` of a critical set is colourable from all lists of size at least
`k - deg_{H \ D}`. -/
theorem Crit.no_choosable {k : ℕ} {H D : Finset V} (hH : Crit G k H) (hD : D ⊆ H)
    (hne : D.Nonempty)
    (hL : ∀ L : V → Finset ℕ, (∀ v ∈ D, k ≤ (L v).card + degIn G (H \ D) v) → ListCol G D L) :
    False := by
  obtain ⟨v, hv⟩ := hne
  refine hH.1 (extend_lists ((hH.2 v (hD hv)).mono ?_) hL)
  intro u hu
  have := mem_sdiff.mp hu
  exact mem_erase.mpr ⟨fun h => this.2 (h ▸ hv), this.1⟩

/-- Minimum degree of a critical set. -/
theorem Crit.le_degIn {k : ℕ} {H : Finset V} (hH : Crit G k H) {v : V} (hv : v ∈ H) :
    k ≤ degIn G H v := by
  by_contra hlt
  refine hH.no_choosable (D := {v}) (singleton_subset_iff.mpr hv) (singleton_nonempty v) ?_
  intro L hL
  have h1 := hL v (mem_singleton_self v)
  have h2 := degIn_mono (G := G) (sdiff_subset (s := H) (t := {v})) v
  have h3 : 0 < (L v).card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp h3
  refine ⟨fun _ => a, fun u hu => by rw [mem_singleton.mp hu]; exact ha, ?_⟩
  intro u hu w hw huw
  rw [mem_singleton.mp hu, mem_singleton.mp hw] at huw
  exact absurd huw (G.loopless.irrefl v)

/-! ### List-colouring a diamond and a six-cycle -/

theorem exists_notMem_of_card {L F : Finset ℕ} (h : F.card < L.card) : ∃ a ∈ L, a ∉ F :=
  Finset.exists_mem_notMem_of_card_lt_card h

/-- Colours for a diamond `p q r s` (`r`, `s` nonadjacent) from lists of sizes 3, 3, 2, 2. -/
theorem diamond_colors (Lp Lq Lr Ls : Finset ℕ) (hp : 3 ≤ Lp.card) (hq : 3 ≤ Lq.card)
    (hr : 2 ≤ Lr.card) (hs : 2 ≤ Ls.card) :
    ∃ a ∈ Lp, ∃ b ∈ Lq, ∃ c ∈ Lr, ∃ d ∈ Ls, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  -- it suffices to colour `r`, `s` so that at most one of the two colours matters for `p`
  have fin : ∀ c ∈ Lr, ∀ d ∈ Ls, (Lp ∩ {c, d}).card ≤ 1 ∨ 4 ≤ Lp.card →
      ∃ a ∈ Lp, ∃ b ∈ Lq, ∃ c ∈ Lr, ∃ d ∈ Ls, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    intro c hc d hd hcd
    obtain ⟨b, hb, hbn⟩ := exists_notMem_of_card (L := Lq) (F := {c, d})
      (lt_of_le_of_lt card_le_two (by omega))
    have hlt : (insert b (Lp ∩ {c, d})).card < Lp.card := by
      have h1 := card_insert_le b (Lp ∩ {c, d})
      have h2 : (Lp ∩ {c, d}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega
    obtain ⟨a, ha, han⟩ := exists_notMem_of_card hlt
    simp only [mem_insert, mem_inter, mem_singleton, not_or, not_and] at han hbn
    exact ⟨a, ha, b, hb, c, hc, d, hd, han.1, (han.2 ha).1, (han.2 ha).2, hbn.1, hbn.2⟩
  by_cases h4 : 4 ≤ Lp.card
  · obtain ⟨c, hc⟩ := card_pos.mp (show 0 < Lr.card by omega)
    obtain ⟨d, hd⟩ := card_pos.mp (show 0 < Ls.card by omega)
    exact fin c hc d hd (Or.inr h4)
  · by_cases hcom : (Lr ∩ Ls).Nonempty
    · obtain ⟨c, hc⟩ := hcom
      refine fin c (mem_inter.mp hc).1 c (mem_inter.mp hc).2 (Or.inl ?_)
      rw [pair_eq_singleton]
      exact (card_le_card inter_subset_right).trans (card_singleton c).le
    · have hdis : Disjoint Lr Ls := by
        rw [Finset.disjoint_iff_inter_eq_empty]; exact not_nonempty_iff_eq_empty.mp hcom
      obtain ⟨e, he, hep⟩ := exists_notMem_of_card (L := Lr ∪ Ls) (F := Lp) (by
        rw [card_union_of_disjoint hdis]; omega)
      rcases mem_union.mp he with he | he
      · obtain ⟨d, hd⟩ := card_pos.mp (show 0 < Ls.card by omega)
        refine fin e he d hd (Or.inl ?_)
        have : Lp ∩ {e, d} ⊆ {d} := by
          intro x hx
          simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl
          · exact absurd hx.1 hep
          · rfl
        exact (card_le_card this).trans (card_singleton d).le
      · obtain ⟨c, hc⟩ := card_pos.mp (show 0 < Lr.card by omega)
        refine fin c hc e he (Or.inl ?_)
        have : Lp ∩ {c, e} ⊆ {c} := by
          intro x hx
          simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl
          · rfl
          · exact absurd hx.1 hep
        exact (card_le_card this).trans (card_singleton c).le

/-- Going round a six-cycle from a vertex whose colour is not in the list of its last neighbour. -/
theorem hexagon_colors_of (L₁ L₂ L₃ L₄ L₅ L₆ : Finset ℕ) (h₂ : 2 ≤ L₂.card) (h₃ : 2 ≤ L₃.card)
    (h₄ : 2 ≤ L₄.card) (h₅ : 2 ≤ L₅.card) (h₆ : 2 ≤ L₆.card)
    (h : ∃ a ∈ L₁, a ∉ L₆) :
    ∃ a₁ ∈ L₁, ∃ a₂ ∈ L₂, ∃ a₃ ∈ L₃, ∃ a₄ ∈ L₄, ∃ a₅ ∈ L₅, ∃ a₆ ∈ L₆,
      a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₃ ≠ a₄ ∧ a₄ ≠ a₅ ∧ a₅ ≠ a₆ ∧ a₆ ≠ a₁ := by
  obtain ⟨a₁, ha₁, hn⟩ := h
  have nxt : ∀ (L : Finset ℕ) (a : ℕ), 2 ≤ L.card → ∃ b ∈ L, a ≠ b := by
    intro L a hL
    obtain ⟨b, hb, hb'⟩ := exists_notMem_of_card (L := L) (F := {a})
      (by rw [card_singleton]; omega)
    exact ⟨b, hb, fun h => hb' (mem_singleton.mpr h.symm)⟩
  obtain ⟨a₂, ha₂, e₂⟩ := nxt L₂ a₁ h₂
  obtain ⟨a₃, ha₃, e₃⟩ := nxt L₃ a₂ h₃
  obtain ⟨a₄, ha₄, e₄⟩ := nxt L₄ a₃ h₄
  obtain ⟨a₅, ha₅, e₅⟩ := nxt L₅ a₄ h₅
  obtain ⟨a₆, ha₆, e₆⟩ := nxt L₆ a₅ h₆
  exact ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, a₅, ha₅, a₆, ha₆, e₂, e₃, e₄, e₅, e₆,
    fun h => hn (h ▸ ha₆)⟩

/-- A six-cycle is colourable from lists of size at least two. -/
theorem hexagon_colors (L₁ L₂ L₃ L₄ L₅ L₆ : Finset ℕ) (h₁ : 2 ≤ L₁.card) (h₂ : 2 ≤ L₂.card)
    (h₃ : 2 ≤ L₃.card) (h₄ : 2 ≤ L₄.card) (h₅ : 2 ≤ L₅.card) (h₆ : 2 ≤ L₆.card) :
    ∃ a₁ ∈ L₁, ∃ a₂ ∈ L₂, ∃ a₃ ∈ L₃, ∃ a₄ ∈ L₄, ∃ a₅ ∈ L₅, ∃ a₆ ∈ L₆,
      a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₃ ≠ a₄ ∧ a₄ ≠ a₅ ∧ a₅ ≠ a₆ ∧ a₆ ≠ a₁ := by
  by_cases e1 : L₁ ⊆ L₆
  swap
  · exact hexagon_colors_of _ _ _ _ _ _ h₂ h₃ h₄ h₅ h₆ (not_subset.mp e1)
  by_cases e2 : L₂ ⊆ L₁
  swap
  · obtain ⟨b₁, k₁, b₂, k₂, b₃, k₃, b₄, k₄, b₅, k₅, b₆, k₆, q₁, q₂, q₃, q₄, q₅, q₆⟩ :=
      hexagon_colors_of L₂ L₃ L₄ L₅ L₆ L₁ h₃ h₄ h₅ h₆ h₁ (not_subset.mp e2)
    exact ⟨b₆, k₆, b₁, k₁, b₂, k₂, b₃, k₃, b₄, k₄, b₅, k₅, q₆, q₁, q₂, q₃, q₄, q₅⟩
  by_cases e3 : L₃ ⊆ L₂
  swap
  · obtain ⟨b₁, k₁, b₂, k₂, b₃, k₃, b₄, k₄, b₅, k₅, b₆, k₆, q₁, q₂, q₃, q₄, q₅, q₆⟩ :=
      hexagon_colors_of L₃ L₄ L₅ L₆ L₁ L₂ h₄ h₅ h₆ h₁ h₂ (not_subset.mp e3)
    exact ⟨b₅, k₅, b₆, k₆, b₁, k₁, b₂, k₂, b₃, k₃, b₄, k₄, q₅, q₆, q₁, q₂, q₃, q₄⟩
  by_cases e4 : L₄ ⊆ L₃
  swap
  · obtain ⟨b₁, k₁, b₂, k₂, b₃, k₃, b₄, k₄, b₅, k₅, b₆, k₆, q₁, q₂, q₃, q₄, q₅, q₆⟩ :=
      hexagon_colors_of L₄ L₅ L₆ L₁ L₂ L₃ h₅ h₆ h₁ h₂ h₃ (not_subset.mp e4)
    exact ⟨b₄, k₄, b₅, k₅, b₆, k₆, b₁, k₁, b₂, k₂, b₃, k₃, q₄, q₅, q₆, q₁, q₂, q₃⟩
  by_cases e5 : L₅ ⊆ L₄
  swap
  · obtain ⟨b₁, k₁, b₂, k₂, b₃, k₃, b₄, k₄, b₅, k₅, b₆, k₆, q₁, q₂, q₃, q₄, q₅, q₆⟩ :=
      hexagon_colors_of L₅ L₆ L₁ L₂ L₃ L₄ h₆ h₁ h₂ h₃ h₄ (not_subset.mp e5)
    exact ⟨b₃, k₃, b₄, k₄, b₅, k₅, b₆, k₆, b₁, k₁, b₂, k₂, q₃, q₄, q₅, q₆, q₁, q₂⟩
  -- now `L₅ ⊆ L₄ ⊆ L₃ ⊆ L₂ ⊆ L₁ ⊆ L₆`; two colours of `L₅` alternate
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < L₅.card by omega)
  have i4 := e5
  have i3 := i4.trans e4
  have i2 := i3.trans e3
  have i1 := i2.trans e2
  have i6 := i1.trans e1
  exact ⟨a, i1 ha, b, i2 hb, a, i3 ha, b, i4 hb, a, ha, b, i6 hb,
    hab, hab.symm, hab, hab.symm, hab, hab.symm⟩

/-! ### Low vertices of a critical set -/

/-- In `G[H]`, the list left to a vertex of degree `k` is at least its degree inside `D`. -/
theorem low_list {k : ℕ} {H D : Finset V} (hD : D ⊆ H) {v : V} (hv : degIn G H v = k) {l d : ℕ}
    (hl : k ≤ l + degIn G (H \ D) v) (hd : d ≤ degIn G D v) : d ≤ l := by
  have h := degIn_union (G := G) (disjoint_sdiff (s := D) (t := H)) v
  rw [union_sdiff_of_subset hD] at h
  omega

omit [DecidableEq V] in
theorem le_degIn_of_subset {D T : Finset V} {v : V} (hT : T ⊆ D) (hadj : ∀ t ∈ T, G.Adj v t) :
    T.card ≤ degIn G D v :=
  card_le_card fun t ht => mem_anchors.mpr ⟨hT ht, hadj t ht⟩

/-- Four vertices of degree `k` in a `k`-critical set do not induce a diamond. -/
theorem Crit.no_low_diamond {k : ℕ} {H : Finset V} (hH : Crit G k H) {p q r s : V}
    (hmem : ∀ t ∈ ({p, q, r, s} : Finset V), t ∈ H ∧ degIn G H t = k)
    (pq : G.Adj p q) (pr : G.Adj p r) (qr : G.Adj q r) (ps : G.Adj p s) (qs : G.Adj q s)
    (hrs : r ≠ s) : G.Adj r s := by
  by_contra nrs
  have hD : ({p, q, r, s} : Finset V) ⊆ H := fun t ht => (hmem t ht).1
  refine hH.no_choosable hD ⟨p, mem_insert_self _ _⟩ ?_
  intro L hL
  have mp : p ∈ ({p, q, r, s} : Finset V) := by simp
  have mq : q ∈ ({p, q, r, s} : Finset V) := by simp
  have mr : r ∈ ({p, q, r, s} : Finset V) := by simp
  have ms : s ∈ ({p, q, r, s} : Finset V) := by simp
  have kp : 3 ≤ (L p).card := by
    refine low_list hD (hmem p mp).2 (hL p mp) ?_
    have : ({q, r, s} : Finset V).card = 3 := card_eq_three.mpr ⟨q, r, s, qr.ne, qs.ne, hrs, rfl⟩
    rw [← this]
    exact le_degIn_of_subset (by intro t; simp; tauto) (by simp [pq, pr, ps])
  have kq : 3 ≤ (L q).card := by
    refine low_list hD (hmem q mq).2 (hL q mq) ?_
    have : ({p, r, s} : Finset V).card = 3 := card_eq_three.mpr ⟨p, r, s, pr.ne, ps.ne, hrs, rfl⟩
    rw [← this]
    exact le_degIn_of_subset (by intro t; simp; tauto) (by simp [pq.symm, qr, qs])
  have kr : 2 ≤ (L r).card := by
    refine low_list hD (hmem r mr).2 (hL r mr) ?_
    rw [← card_pair pq.ne]
    exact le_degIn_of_subset (by intro t; simp; tauto) (by simp [pr.symm, qr.symm])
  have ks : 2 ≤ (L s).card := by
    refine low_list hD (hmem s ms).2 (hL s ms) ?_
    rw [← card_pair pq.ne]
    exact le_degIn_of_subset (by intro t; simp; tauto) (by simp [ps.symm, qs.symm])
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e1, e2, e3, e4, e5⟩ := diamond_colors _ _ _ _ kp kq kr ks
  obtain ⟨f, fp, fq, fr, fs⟩ : ∃ f : V → ℕ, f p = a ∧ f q = b ∧ f r = c ∧ f s = d :=
    ⟨fun v => if v = p then a else if v = q then b else if v = r then c else d, by simp,
      by simp [pq.ne'], by simp [pr.ne', qr.ne'], by simp [ps.ne', qs.ne', hrs.symm]⟩
  refine ⟨f, ?_, ?_⟩
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rw [fp]; exact ha
    · rw [fq]; exact hb
    · rw [fr]; exact hc
    · rw [fs]; exact hd
  · intro u hu v hv huv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd huv (G.loopless.irrefl _)
      | exact absurd huv nrs
      | exact absurd huv.symm nrs
      | simp only [fp, fq, fr, fs]; first | assumption | (apply Ne.symm; assumption)

/-- Six vertices of degree `k` in a `k`-critical set do not induce a six-cycle. -/
theorem Crit.no_low_hexagon {k : ℕ} {H : Finset V} (hH : Crit G k H) {p₁ p₂ p₃ p₄ p₅ p₆ : V}
    (hmem : ∀ t ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset V), t ∈ H ∧ degIn G H t = k)
    (hnd : [p₁, p₂, p₃, p₄, p₅, p₆].Nodup)
    (a₁ : G.Adj p₁ p₂) (a₂ : G.Adj p₂ p₃) (a₃ : G.Adj p₃ p₄) (a₄ : G.Adj p₄ p₅)
    (a₅ : G.Adj p₅ p₆) (a₆ : G.Adj p₆ p₁)
    (n13 : ¬ G.Adj p₁ p₃) (n14 : ¬ G.Adj p₁ p₄) (n15 : ¬ G.Adj p₁ p₅) (n24 : ¬ G.Adj p₂ p₄)
    (n25 : ¬ G.Adj p₂ p₅) (n26 : ¬ G.Adj p₂ p₆) (n35 : ¬ G.Adj p₃ p₅) (n36 : ¬ G.Adj p₃ p₆)
    (n46 : ¬ G.Adj p₄ p₆) : False := by
  have hD : ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset V) ⊆ H := fun t ht => (hmem t ht).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨d12, d13, d14, d15, d16⟩, ⟨d23, d24, d25, d26⟩, ⟨d34, d35, d36⟩, ⟨d45, d46⟩, d56⟩ := hnd
  refine hH.no_choosable hD ⟨p₁, mem_insert_self _ _⟩ ?_
  intro L hL
  have two : ∀ t x y : V, t ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset V) →
      x ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset V) → y ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset V) →
      x ≠ y → G.Adj t x → G.Adj t y → 2 ≤ (L t).card := by
    intro t x y ht hx hy hxy htx hty
    refine low_list hD (hmem t ht).2 (hL t ht) ?_
    rw [← card_pair hxy]
    refine le_degIn_of_subset ?_ ?_
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hx
      · rw [mem_singleton.mp hu]; exact hy
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact htx
      · rw [mem_singleton.mp hu]; exact hty
  obtain ⟨c₁, h₁, c₂, h₂, c₃, h₃, c₄, h₄, c₅, h₅, c₆, h₆, e1, e2, e3, e4, e5, e6⟩ :=
    hexagon_colors (L p₁) (L p₂) (L p₃) (L p₄) (L p₅) (L p₆)
      (two p₁ p₂ p₆ (by simp) (by simp) (by simp) d26 a₁ a₆.symm)
      (two p₂ p₁ p₃ (by simp) (by simp) (by simp) d13 a₁.symm a₂)
      (two p₃ p₂ p₄ (by simp) (by simp) (by simp) d24 a₂.symm a₃)
      (two p₄ p₃ p₅ (by simp) (by simp) (by simp) d35 a₃.symm a₄)
      (two p₅ p₄ p₆ (by simp) (by simp) (by simp) d46 a₄.symm a₅)
      (two p₆ p₅ p₁ (by simp) (by simp) (by simp) (Ne.symm d15) a₅.symm a₆)
  obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ : ∃ f : V → ℕ,
      f p₁ = c₁ ∧ f p₂ = c₂ ∧ f p₃ = c₃ ∧ f p₄ = c₄ ∧ f p₅ = c₅ ∧ f p₆ = c₆ :=
    ⟨fun v => if v = p₁ then c₁ else if v = p₂ then c₂ else if v = p₃ then c₃ else
        if v = p₄ then c₄ else if v = p₅ then c₅ else c₆, by simp, by simp [Ne.symm d12],
      by simp [Ne.symm d13, Ne.symm d23], by simp [Ne.symm d14, Ne.symm d24, Ne.symm d34],
      by simp [Ne.symm d15, Ne.symm d25, Ne.symm d35, Ne.symm d45],
      by simp [Ne.symm d16, Ne.symm d26, Ne.symm d36, Ne.symm d46, Ne.symm d56]⟩
  refine ⟨f, ?_, ?_⟩
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f1]; exact h₁
    · rw [f2]; exact h₂
    · rw [f3]; exact h₃
    · rw [f4]; exact h₄
    · rw [f5]; exact h₅
    · rw [f6]; exact h₆
  · intro u hu v hv huv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd huv (G.loopless.irrefl _)
      | exact absurd huv (by assumption)
      | exact absurd huv.symm (by assumption)
      | (simp only [f1, f2, f3, f4, f5, f6]
         first | assumption | (apply Ne.symm; assumption))

end BK9
