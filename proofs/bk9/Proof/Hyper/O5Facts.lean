import Hyper.O5

/-!
# Facts about O₅ (v3 note A-019)

* `o5_not_hcol`: `O₅` is not 4-colourable.
* `o5_del_hcol`: `O₅` minus any vertex is 4-colourable.
* `IsO5.rem`: in a hypergraph with an `O₅` component and some removable vertex (four colours),
  every vertex of the component is removable.
* `IsO5.hdeg_x` … `IsO5.hdeg_g₂`: the degrees in the component are 5 at `x`, `y` and 4 elsewhere.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-! ### Helpers -/

/-- A colouring separates the two ends of a pair-edge. -/
theorem col_pair {E : Finset (Finset V)} {c : V → ℕ}
    (hc : ∀ e ∈ E, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) {a b : V} (h : ({a, b} : Finset V) ∈ E) :
    c a ≠ c b := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hc _ h
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact absurd rfl hpq
  · exact hpq
  · exact hpq.symm
  · exact absurd rfl hpq

/-- A pair with differently coloured ends is not monochromatic. -/
theorem pair_good {c : V → ℕ} {a b : V} (h : c a ≠ c b) :
    ∃ p ∈ ({a, b} : Finset V), ∃ q ∈ ({a, b} : Finset V), c p ≠ c q :=
  ⟨a, by simp, b, by simp, h⟩

/-- Equality of two pairs. -/
theorem pair_eq_pair_iff' {a b c d : V} :
    ({a, b} : Finset V) = {c, d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  rw [← Finset.coe_inj]
  push_cast
  exact Set.pair_eq_pair_iff

/-- Five pairwise different numbers below four do not exist. -/
theorem five_lt_four {a b c d e : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (he : e < 4) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e) (h5 : b ≠ c) (h6 : b ≠ d)
    (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) : False := by omega

/-- Turn `hn : [t₁, …, g₂].Nodup` into the 36 inequalities (in `hn`) and their 36 mirror images
(in `hr`), each as one conjunction usable by `simp`. -/
macro "o5_prep " hn:ident hr:ident : tactic => `(tactic| (
  have $hr := List.nodup_reverse.mpr $hn
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at $hn:ident $hr:ident))

/-- Every edge of `O₅` lies inside the nine vertices. -/
theorem o5Edges_sub {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V} {e : Finset V}
    (he : e ∈ o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : e ⊆ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ := by
  simp only [o5Edges, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl <;> simp [o5Verts, insert_subset_iff]

/-- The colouring of the nine vertices with prescribed values (and `0` elsewhere). -/
def o5col (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℕ) (v : V) : ℕ :=
  if v = t₁ then a₁ else if v = t₂ then a₂ else if v = t₃ then a₃ else if v = x then a₄ else
  if v = y then a₅ else if v = f₁ then a₆ else if v = f₂ then a₇ else if v = g₁ then a₈ else
  if v = g₂ then a₉ else 0

theorem o5col_lt {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V} {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℕ}
    (h₁ : a₁ < 4) (h₂ : a₂ < 4) (h₃ : a₃ < 4) (h₄ : a₄ < 4) (h₅ : a₅ < 4) (h₆ : a₆ < 4)
    (h₇ : a₇ < 4) (h₈ : a₈ < 4) (h₉ : a₉ < 4) (v : V) :
    o5col t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ v < 4 := by
  unfold o5col
  split_ifs <;> omega

/-- A colouring that handles every edge of `O₅` avoiding `u` colours `O₅ - u`. -/
theorem o5_del_aux {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ u : V} (c : V → ℕ) (hc : ∀ v, c v < 4)
    (H : ∀ e ∈ o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, u ∉ e → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    HCol (del (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) u) 4 :=
  ⟨c, hc, fun e he => H e (mem_del.mp he).1 (mem_del.mp he).2⟩

set_option hygiene false in
/-- Check the 19 edges for an `o5col` colouring: an edge through the deleted vertex contradicts
`hue`, any other edge has differently coloured ends. -/
macro "o5_check " he:ident hue:ident hn:ident hr:ident : tactic => `(tactic| (
  simp only [o5Edges, mem_insert, mem_singleton] at $he:ident
  rcases $he:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | (simp at $hue:ident <;> fail)
  | (refine pair_good ?_; simp [o5col, $hn:ident, $hr:ident])))

/-! ### Colourings -/

set_option linter.unusedVariables false in
/-- O₅ is not 4-colourable.  (The hypothesis `hn` is not needed.) -/
theorem o5_not_hcol {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (hn : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup) :
    ¬ HCol (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) 4 := by
  rintro ⟨c, hc1, hc2⟩
  have e1 : c t₁ ≠ c t₂ := col_pair hc2 (by simp [o5Edges])
  have e2 : c t₁ ≠ c t₃ := col_pair hc2 (by simp [o5Edges])
  have e3 : c t₂ ≠ c t₃ := col_pair hc2 (by simp [o5Edges])
  have e4 : c x ≠ c t₁ := col_pair hc2 (by simp [o5Edges])
  have e5 : c x ≠ c t₂ := col_pair hc2 (by simp [o5Edges])
  have e6 : c x ≠ c t₃ := col_pair hc2 (by simp [o5Edges])
  have e7 : c y ≠ c t₁ := col_pair hc2 (by simp [o5Edges])
  have e8 : c y ≠ c t₂ := col_pair hc2 (by simp [o5Edges])
  have e9 : c y ≠ c t₃ := col_pair hc2 (by simp [o5Edges])
  have e10 : c f₁ ≠ c f₂ := col_pair hc2 (by simp [o5Edges])
  have e11 : c f₁ ≠ c g₁ := col_pair hc2 (by simp [o5Edges])
  have e12 : c f₁ ≠ c g₂ := col_pair hc2 (by simp [o5Edges])
  have e13 : c f₂ ≠ c g₁ := col_pair hc2 (by simp [o5Edges])
  have e14 : c f₂ ≠ c g₂ := col_pair hc2 (by simp [o5Edges])
  have e15 : c g₁ ≠ c g₂ := col_pair hc2 (by simp [o5Edges])
  have e16 : c x ≠ c f₁ := col_pair hc2 (by simp [o5Edges])
  have e17 : c x ≠ c f₂ := col_pair hc2 (by simp [o5Edges])
  have e18 : c y ≠ c g₁ := col_pair hc2 (by simp [o5Edges])
  have e19 : c y ≠ c g₂ := col_pair hc2 (by simp [o5Edges])
  by_cases hxy : c x = c y
  · exact five_lt_four (hc1 x) (hc1 f₁) (hc1 f₂) (hc1 g₁) (hc1 g₂) e16 e17 (hxy ▸ e18)
      (hxy ▸ e19) e10 e11 e12 e13 e14 e15
  · exact five_lt_four (hc1 t₁) (hc1 t₂) (hc1 t₃) (hc1 x) (hc1 y) e1 e2 e4.symm e7.symm e3
      e5.symm e8.symm e6.symm e9.symm hxy

/-- O₅ minus any vertex is 4-colourable. -/
theorem o5_del_hcol {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (hn : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup) {u : V}
    (hu : u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    HCol (del (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) u) 4 := by
  o5_prep hn hr
  simp only [o5Verts, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine o5_del_aux (o5col u t₂ t₃ x y f₁ f₂ g₁ g₂ 0 2 3 0 1 1 2 0 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ u t₃ x y f₁ f₂ g₁ g₂ 2 0 3 0 1 1 2 0 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ u x y f₁ f₂ g₁ g₂ 2 3 0 0 1 1 2 0 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ t₃ u y f₁ f₂ g₁ g₂ 1 2 3 0 0 0 1 2 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ t₃ x u f₁ f₂ g₁ g₂ 1 2 3 0 0 2 3 0 1)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ t₃ x y u f₂ g₁ g₂ 1 2 3 0 0 0 1 2 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ t₃ x y f₁ u g₁ g₂ 1 2 3 0 0 1 0 2 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ t₃ x y f₁ f₂ u g₂ 1 2 3 0 0 1 2 0 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ t₃ x y f₁ f₂ g₁ u 1 2 3 0 0 1 2 3 0)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr

/-! ### An O₅ component -/

/-- In a hypergraph with an O₅ component and some vertex removable for four colours, every vertex
of the component is removable. -/
theorem IsO5.rem {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) (hd : ∃ d, Rem E 4 d) :
    ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, Rem E 4 u := by
  obtain ⟨d, c, hc1, hc2⟩ := hd
  have hdV : d ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ := by
    by_contra hd'
    exact o5_not_hcol h.nodup ⟨c, hc1, fun e he =>
      hc2 e (mem_del.mpr ⟨h.sub he, fun hde => hd' (o5Edges_sub he hde)⟩)⟩
  intro u hu
  obtain ⟨cu, hcu1, hcu2⟩ := o5_del_hcol h.nodup hu
  refine ⟨fun v => if v ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ then cu v else c v, fun v => ?_,
    fun e he => ?_⟩
  · by_cases hv : v ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
    · simp only [hv, ite_true]
      exact hcu1 v
    · simp only [hv, ite_false]
      exact hc1 v
  · obtain ⟨heE, hue⟩ := mem_del.mp he
    by_cases hm : ∃ w ∈ e, w ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
    · have heO := h.comp e heE hm
      obtain ⟨a, ha, b, hb, hab⟩ := hcu2 e (mem_del.mpr ⟨heO, hue⟩)
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [o5Edges_sub heO ha, o5Edges_sub heO hb, ite_true]
      exact hab
    · have hm' : ∀ w ∈ e, w ∉ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ := fun w hw hw' =>
        hm ⟨w, hw, hw'⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hc2 e (mem_del.mpr ⟨heE, fun hde => hm' d hde hdV⟩)
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [hm' a ha, hm' b hb, ite_false]
      exact hab

/-- The edges of `E` through a vertex of the component are the edges of `O₅` through it. -/
theorem IsO5.filter_eq {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {v : V}
    (hv : v ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    (E.filter fun e => v ∈ e) = (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂).filter fun e => v ∈ e := by
  ext e
  simp only [mem_filter]
  exact ⟨fun ⟨he, hve⟩ => ⟨h.comp e he ⟨v, hve, hv⟩, hve⟩, fun ⟨he, hve⟩ => ⟨h.sub he, hve⟩⟩

/-- Compute a degree in the component. -/
macro "o5_deg " h:ident : tactic => `(tactic| (
  have hn := IsO5.nodup $h
  o5_prep hn hr
  unfold hdeg
  rw [IsO5.filter_eq $h (by simp [o5Verts])]
  simp [o5Edges, filter_insert, filter_singleton, pair_eq_pair_iff', hn, hr]))

/-- Degrees in a hypergraph with an O₅ component. -/
theorem IsO5.hdeg_x {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E x = 5 := by
  o5_deg h

theorem IsO5.hdeg_y {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E y = 5 := by
  o5_deg h

theorem IsO5.hdeg_t₁ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E t₁ = 4 := by
  o5_deg h

theorem IsO5.hdeg_t₂ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E t₂ = 4 := by
  o5_deg h

theorem IsO5.hdeg_t₃ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E t₃ = 4 := by
  o5_deg h

theorem IsO5.hdeg_f₁ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E f₁ = 4 := by
  o5_deg h

theorem IsO5.hdeg_f₂ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E f₂ = 4 := by
  o5_deg h

theorem IsO5.hdeg_g₁ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E g₁ = 4 := by
  o5_deg h

theorem IsO5.hdeg_g₂ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E g₂ = 4 := by
  o5_deg h

end BK9.Hyper
