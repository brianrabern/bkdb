import Hyper.Basic

/-!
# Removable vertices in a hypergraph

* `hcol_of_free`: a colouring of `E - v` and a colour free at `v` colour `E`.
* `le_hdeg_of_rem`: if `E` is not `k`-colourable, a removable vertex lies in at least `k` edges.
* `rem_of_edge`: **trading the hole.**  If a removable `v` lies in at most `k` edges, every other
  vertex of every edge through `v` is removable.
* `inside`, `hcol_add`, `hcol_split`: a family is `(a + b)`-colourable iff its vertices split into
  an `a`-colourable and a `b`-colourable side (edges meeting both sides are free).
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

theorem hcol_of_free {E : Finset (Finset V)} {k : ℕ} {v : V} {c : V → ℕ} (hc1 : ∀ x, c x < k)
    (hc2 : ∀ e ∈ del E v, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) {a : ℕ} (ha : a < k)
    (hfree : ∀ e ∈ E, v ∈ e → ∃ w ∈ e, w ≠ v ∧ c w ≠ a) : HCol E k := by
  refine ⟨Function.update c v a, ?_, ?_⟩
  · intro x
    by_cases h : x = v
    · subst h
      rw [Function.update_self]
      exact ha
    · rw [Function.update_of_ne h]
      exact hc1 x
  · intro e he
    by_cases hv : v ∈ e
    · obtain ⟨w, hw, hwv, hwa⟩ := hfree e he hv
      refine ⟨w, hw, v, hv, ?_⟩
      rw [Function.update_of_ne hwv, Function.update_self]
      exact hwa
    · obtain ⟨x, hx, y, hy, hxy⟩ := hc2 e (mem_del.mpr ⟨he, hv⟩)
      refine ⟨x, hx, y, hy, ?_⟩
      rw [Function.update_of_ne (fun h : x = v => hv (h ▸ hx)),
        Function.update_of_ne (fun h : y = v => hv (h ▸ hy))]
      exact hxy

/-- Some member of `e` other than `v` (junk value `v` if there is none). -/
noncomputable def pick (v : V) (e : Finset V) : V :=
  if h : (e.erase v).Nonempty then h.choose else v

theorem pick_spec {v : V} {e : Finset V} (he : 2 ≤ e.card) (hv : v ∈ e) :
    pick v e ∈ e ∧ pick v e ≠ v := by
  have hne : (e.erase v).Nonempty := by
    rw [← card_pos, card_erase_of_mem hv]
    omega
  unfold pick
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact ⟨(mem_erase.mp hne.choose_spec).2, (mem_erase.mp hne.choose_spec).1⟩

/-- If `E` is not `k`-colourable, a removable vertex lies in at least `k` edges. -/
theorem le_hdeg_of_rem {E : Finset (Finset V)} {k : ℕ} {v : V} (hwf : WF E)
    (hE : ¬ HCol E k) (hr : Rem E k v) : k ≤ hdeg E v := by
  by_contra hlt
  obtain ⟨c, hc1, hc2⟩ := hr
  have hcard : (((E.filter fun e => v ∈ e).image fun e => c (pick v e))).card
      < (range k).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le (not_le.mp hlt)
  obtain ⟨a, ha, hna⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine hE (hcol_of_free hc1 hc2 (mem_range.mp ha) fun e he hv => ?_)
  obtain ⟨h1, h2⟩ := pick_spec (hwf e he) hv
  exact ⟨pick v e, h1, h2, fun h => hna (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hv⟩, h⟩)⟩

/-- **Trading the hole.**  If `E` is not `k`-colourable, `v` is removable and lies in at most `k`
edges, then every other vertex of an edge through `v` is removable. -/
theorem rem_of_edge {E : Finset (Finset V)} {k : ℕ} {v u : V} {e₀ : Finset V} (hwf : WF E)
    (hE : ¬ HCol E k) (hr : Rem E k v) (hd : hdeg E v ≤ k) (he₀ : e₀ ∈ E) (hv : v ∈ e₀)
    (hu : u ∈ e₀) (huv : u ≠ v) : Rem E k u := by
  obtain ⟨c, hc1, hc2⟩ := hr
  refine ⟨Function.update c v (c u), ?_, ?_⟩
  · intro x
    by_cases h : x = v
    · subst h
      rw [Function.update_self]
      exact hc1 u
    · rw [Function.update_of_ne h]
      exact hc1 x
  · intro g hg
    obtain ⟨hgE, hug⟩ := mem_del.mp hg
    by_cases hvg : v ∈ g
    · -- some member of `g - v` has a colour other than that of `u`
      by_contra hno
      have hall : ∀ w ∈ g, w ≠ v → c w = c u := by
        intro w hw hwv
        by_contra hne
        refine hno ⟨w, hw, v, hvg, ?_⟩
        rw [Function.update_of_ne hwv, Function.update_self]
        exact hne
      have hne : e₀ ≠ g := fun h => hug (h ▸ hu)
      have hge : g ∈ (E.filter fun e => v ∈ e).erase e₀ :=
        mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨hgE, hvg⟩⟩
      have hcard : (insert (c u) (((((E.filter fun e => v ∈ e).erase e₀).erase g).image
          fun e => c (pick v e)))).card < (range k).card := by
        rw [card_range]
        have h1 := card_insert_le (c u) (((((E.filter fun e => v ∈ e).erase e₀).erase g).image
          fun e => c (pick v e)))
        have h2 : (((((E.filter fun e => v ∈ e).erase e₀).erase g).image
            fun e => c (pick v e))).card ≤ (((E.filter fun e => v ∈ e).erase e₀).erase g).card :=
          card_image_le
        have h3 : (((E.filter fun e => v ∈ e).erase e₀).erase g).card + 2 = hdeg E v := by
          rw [card_erase_of_mem hge, card_erase_of_mem (mem_filter.mpr ⟨he₀, hv⟩)]
          have : 2 ≤ (E.filter fun e => v ∈ e).card := by
            have := card_pos.mpr ⟨g, hge⟩
            rw [card_erase_of_mem (mem_filter.mpr ⟨he₀, hv⟩)] at this
            omega
          unfold hdeg
          omega
        omega
      obtain ⟨a, ha, hna⟩ := exists_mem_notMem_of_card_lt_card hcard
      have hacu : c u ≠ a := fun h => hna (h ▸ mem_insert_self _ _)
      refine hE (hcol_of_free hc1 hc2 (mem_range.mp ha) fun e he hve => ?_)
      by_cases h1 : e = e₀
      · exact ⟨u, h1 ▸ hu, huv, hacu⟩
      · by_cases h2 : e = g
        · obtain ⟨hp1, hp2⟩ := pick_spec (hwf g hgE) hvg
          exact ⟨pick v g, h2 ▸ hp1, hp2, (hall _ hp1 hp2) ▸ hacu⟩
        · obtain ⟨hp1, hp2⟩ := pick_spec (hwf e he) hve
          refine ⟨pick v e, hp1, hp2, fun h => hna (mem_insert_of_mem (mem_image.mpr
            ⟨e, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_filter.mpr ⟨he, hve⟩⟩⟩, h⟩))⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hc2 g (mem_del.mpr ⟨hgE, hvg⟩)
      refine ⟨x, hx, y, hy, ?_⟩
      rw [Function.update_of_ne (fun h : x = v => hvg (h ▸ hx)),
        Function.update_of_ne (fun h : y = v => hvg (h ▸ hy))]
      exact hxy

/-! ### Sides -/

/-- The edges contained in `X`. -/
def inside (E : Finset (Finset V)) (X : Finset V) : Finset (Finset V) := E.filter fun e => e ⊆ X

theorem mem_inside {E : Finset (Finset V)} {X e : Finset V} :
    e ∈ inside E X ↔ e ∈ E ∧ e ⊆ X := by
  simp [inside]

theorem inside_subset (E : Finset (Finset V)) (X : Finset V) : inside E X ⊆ E :=
  filter_subset _ _

theorem del_inside {E : Finset (Finset V)} {X : Finset V} {v : V} :
    del (inside E X) v = inside E (X.erase v) := by
  ext e
  simp only [mem_del, mem_inside, subset_erase]
  tauto

/-- Two sides coloured from disjoint palettes colour the whole family. -/
theorem hcol_add {E : Finset (Finset V)} {X Y : Finset V} {a b : ℕ}
    (hX : HCol (inside E X) a) (hY : HCol (inside E Y) b) (hcov : ∀ e ∈ E, e ⊆ X ∪ Y)
    (hdis : Disjoint X Y) (hb : 0 < b) : HCol E (a + b) := by
  obtain ⟨cX, hX1, hX2⟩ := hX
  obtain ⟨cY, hY1, hY2⟩ := hY
  refine ⟨fun v => if v ∈ X then cX v else a + cY v, ?_, ?_⟩
  · intro v
    by_cases h : v ∈ X
    · simp only [h, ite_true]
      have := hX1 v
      omega
    · simp only [h, ite_false]
      have := hY1 v
      omega
  · intro e he
    by_cases h1 : e ⊆ X
    · obtain ⟨x, hx, y, hy, hxy⟩ := hX2 e (mem_inside.mpr ⟨he, h1⟩)
      refine ⟨x, hx, y, hy, ?_⟩
      simp only [h1 hx, h1 hy, ite_true]
      exact hxy
    · by_cases h2 : e ⊆ Y
      · obtain ⟨x, hx, y, hy, hxy⟩ := hY2 e (mem_inside.mpr ⟨he, h2⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        have hxX : x ∉ X := fun h => disjoint_left.mp hdis h (h2 hx)
        have hyX : y ∉ X := fun h => disjoint_left.mp hdis h (h2 hy)
        simp only [hxX, hyX, ite_false]
        omega
      · obtain ⟨x, hx, hxX⟩ := not_subset.mp h1
        obtain ⟨y, hy, hyY⟩ := not_subset.mp h2
        have hyX : y ∈ X := (mem_union.mp (hcov e he hy)).resolve_right hyY
        refine ⟨x, hx, y, hy, ?_⟩
        simp only [hxX, hyX, ite_false, ite_true]
        have := hX1 y
        omega

/-- A colouring with `a + b` colours splits any vertex set into an `a`-colourable and a
`b`-colourable side. -/
theorem hcol_split {E : Finset (Finset V)} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : HCol E (a + b)) (W : Finset V) :
    ∃ X Y, X ∪ Y = W ∧ Disjoint X Y ∧ HCol (inside E X) a ∧ HCol (inside E Y) b := by
  obtain ⟨c, hc1, hc2⟩ := h
  refine ⟨W.filter (fun v => c v < a), W.filter (fun v => ¬ c v < a), ?_, ?_, ?_, ?_⟩
  · ext v
    simp only [mem_union, mem_filter]
    tauto
  · rw [disjoint_left]
    intro v hv hv'
    exact (mem_filter.mp hv').2 (mem_filter.mp hv).2
  · refine ⟨fun v => if c v < a then c v else 0, fun v => ?_, fun e he => ?_⟩
    · by_cases h : c v < a
      · simp only [h, ite_true]
      · simp only [h, ite_false]
        exact ha
    · obtain ⟨heE, hsub⟩ := mem_inside.mp he
      obtain ⟨x, hx, y, hy, hxy⟩ := hc2 e heE
      refine ⟨x, hx, y, hy, ?_⟩
      simp only [(mem_filter.mp (hsub hx)).2, (mem_filter.mp (hsub hy)).2, ite_true]
      exact hxy
  · refine ⟨fun v => c v - a, fun v => ?_, fun e he => ?_⟩
    · have := hc1 v
      show c v - a < b
      omega
    · obtain ⟨heE, hsub⟩ := mem_inside.mp he
      obtain ⟨x, hx, y, hy, hxy⟩ := hc2 e heE
      refine ⟨x, hx, y, hy, ?_⟩
      have h1 := (mem_filter.mp (hsub hx)).2
      have h2 := (mem_filter.mp (hsub hy)).2
      show c x - a ≠ c y - a
      omega

end BK9.Hyper
