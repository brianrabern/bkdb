import BK9.Selection

/-!
# Facts about O₅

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

/-!
# The O₅ case of the matching theorem

`o5_reduction`: with the choice `X` of §4.1, the hypergraph inside `verts E \ X` has no `O₅`
component (given the induction hypothesis and that `E` has no six-clique).

* Part A (`o5r_sdr`, `o5r_assemble`, `o5r_attempt`, `o5r_lists`): a list-colouring statement for
  `O₅` with five colours, proved with Hall's theorem.
* Part B (`o5r_Loc`, `o5r_loc`): the position of the nine vertices in `E`.
* Part C (`o5r_claim`): a colouring of the edges away from the nine vertices extends, unless all
  the "extra" edges are blocked by one colour.
* Part D: the reduced hypergraph and the theorem.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-! ### Part A: list colourings of O₅ -/

/-- A colour below five outside a set of fewer than five colours. -/
theorem o5r_fresh {A : Finset ℕ} (hA : A.card < 5) : ∃ k, k < 5 ∧ k ∉ A := by
  obtain ⟨k, hk, hkA⟩ := exists_mem_notMem_of_card_lt_card (s := A) (t := range 5)
    (by simpa using hA)
  exact ⟨k, mem_range.mp hk, hkA⟩

/-- Distinct colours below five on `K`, avoiding the sets `A u`: Hall's condition holds when all
vertices but one have large lists and the union of the lists is large. -/
theorem o5r_sdr {K : Finset V} {A : V → Finset ℕ} (f : V)
    (h1 : ∀ u ∈ K, u ≠ f → (A u).card + K.card ≤ 6)
    (h2 : f ∈ K → (A f).card ≤ 4)
    {S : Finset ℕ} (hS : S ⊆ range 5) (hSc : K.card ≤ S.card)
    (hSu : ∀ k ∈ S, ∃ u ∈ K, k ∉ A u) :
    ∃ γ : V → ℕ, (∀ u ∈ K, γ u < 5 ∧ γ u ∉ A u) ∧ Set.InjOn γ K := by
  have hsd : ∀ u, 5 - (A u).card ≤ (range 5 \ A u).card := fun u => by
    simpa using le_card_sdiff (A u) (range 5)
  obtain ⟨γ, hγ, hinj⟩ := clique_sdr (K := K) (L := fun u => range 5 \ A u) (by
    intro K' hK'
    by_cases hKK : K' = K
    · subst hKK
      refine hSc.trans (card_le_card ?_)
      intro k hk
      obtain ⟨u, hu, hku⟩ := hSu k hk
      exact mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hS hk, hku⟩⟩
    · have hlt : K'.card < K.card := card_lt_card (ssubset_of_subset_of_ne hK' hKK)
      have hsub : ∀ u ∈ K', (range 5 \ A u).card ≤ (K'.biUnion fun u => range 5 \ A u).card :=
        fun u hu => card_le_card (subset_biUnion_of_mem (fun u => range 5 \ A u) hu)
      by_cases hex : ∃ u ∈ K', u ≠ f
      · obtain ⟨u, hu, huf⟩ := hex
        have h3 := h1 u (hK' hu) huf
        have h4 := hsd u
        have h5 := hsub u hu
        omega
      · push Not at hex
        rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
        · simp
        · have hK1 : K'.card ≤ 1 :=
            card_le_one.mpr fun a ha b hb => (hex a ha).trans (hex b hb).symm
          have huf := hex u hu
          subst huf
          have h3 := h2 (hK' hu)
          have h4 := hsd u
          have h5 := hsub u hu
          omega)
  refine ⟨γ, fun u hu => ?_, hinj⟩
  have := hγ u hu
  simp only [mem_sdiff, mem_range] at this
  exact this

/-- The colourings of the nine vertices that are sought: five colours, proper on the 19 edges,
avoiding the set `B u` at `u`. -/
def o5r_Good (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) (B : V → Finset ℕ) (γ : V → ℕ) : Prop :=
  (∀ v, γ v < 5) ∧ (∀ e ∈ o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, ∃ a ∈ e, ∃ b ∈ e, γ a ≠ γ b) ∧
    ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, γ u ∉ B u

/-- Colours for `x`, `y`, the triangle and the four-clique fit together. -/
theorem o5r_assemble {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (hn : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup)
    {B : V → Finset ℕ} {cx cy : ℕ} (hcx : cx < 5) (hcy : cy < 5) (hx : cx ∉ B x) (hy : cy ∉ B y)
    (hT : ∃ γ : V → ℕ, (∀ u ∈ ({t₁, t₂, t₃} : Finset V),
      γ u < 5 ∧ γ u ∉ insert cx (insert cy (B u))) ∧ Set.InjOn γ ({t₁, t₂, t₃} : Finset V))
    (hF : ∃ γ : V → ℕ, (∀ u ∈ ({f₁, f₂, g₁, g₂} : Finset V),
      γ u < 5 ∧ γ u ∉ insert (if u = f₁ ∨ u = f₂ then cx else cy) (B u)) ∧
      Set.InjOn γ ({f₁, f₂, g₁, g₂} : Finset V)) :
    ∃ γ, o5r_Good t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ B γ := by
  obtain ⟨γT, hγT, hTinj⟩ := hT
  obtain ⟨γF, hγF, hFinj⟩ := hF
  o5_prep hn hr
  have a1 := hγT t₁ (by simp)
  have a2 := hγT t₂ (by simp)
  have a3 := hγT t₃ (by simp)
  have b1 := hγF f₁ (by simp)
  have b2 := hγF f₂ (by simp)
  have b3 := hγF g₁ (by simp)
  have b4 := hγF g₂ (by simp)
  simp only [mem_insert, not_or, true_or, or_true, ite_true, hn, hr, ite_false, or_self]
    at a1 a2 a3 b1 b2 b3 b4
  obtain ⟨a11, a12, a13, a14⟩ := a1
  obtain ⟨a21, a22, a23, a24⟩ := a2
  obtain ⟨a31, a32, a33, a34⟩ := a3
  obtain ⟨b11, b12, b13⟩ := b1
  obtain ⟨b21, b22, b23⟩ := b2
  obtain ⟨b31, b32, b33⟩ := b3
  obtain ⟨b41, b42, b43⟩ := b4
  have i12 : γT t₁ ≠ γT t₂ := hTinj.ne (by simp) (by simp) hn.1.1
  have i13 : γT t₁ ≠ γT t₃ := hTinj.ne (by simp) (by simp) hn.1.2.1
  have i23 : γT t₂ ≠ γT t₃ := hTinj.ne (by simp) (by simp) hn.2.1.1
  have j12 : γF f₁ ≠ γF f₂ := hFinj.ne (by simp) (by simp) (by simp [hn])
  have j13 : γF f₁ ≠ γF g₁ := hFinj.ne (by simp) (by simp) (by simp [hn])
  have j14 : γF f₁ ≠ γF g₂ := hFinj.ne (by simp) (by simp) (by simp [hn])
  have j23 : γF f₂ ≠ γF g₁ := hFinj.ne (by simp) (by simp) (by simp [hn])
  have j24 : γF f₂ ≠ γF g₂ := hFinj.ne (by simp) (by simp) (by simp [hn])
  have j34 : γF g₁ ≠ γF g₂ := hFinj.ne (by simp) (by simp) (by simp [hn])
  obtain ⟨γ, hγd⟩ : ∃ γ : V → ℕ, γ = o5col t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ (γT t₁) (γT t₂) (γT t₃) cx cy
    (γF f₁) (γF f₂) (γF g₁) (γF g₂) := ⟨_, rfl⟩
  have e1 : γ t₁ = γT t₁ := by simp [hγd, o5col]
  have e2 : γ t₂ = γT t₂ := by simp [hγd, o5col, hr]
  have e3 : γ t₃ = γT t₃ := by simp [hγd, o5col, hr]
  have e4 : γ x = cx := by simp [hγd, o5col, hr]
  have e5 : γ y = cy := by simp [hγd, o5col, hr]
  have e6 : γ f₁ = γF f₁ := by simp [hγd, o5col, hr]
  have e7 : γ f₂ = γF f₂ := by simp [hγd, o5col, hr]
  have e8 : γ g₁ = γF g₁ := by simp [hγd, o5col, hr]
  have e9 : γ g₂ = γF g₂ := by simp [hγd, o5col, hr]
  refine ⟨γ, fun v => ?_, fun e he => ?_, fun u hu => ?_⟩
  · rw [hγd]
    unfold o5col
    split_ifs <;> omega
  · simp only [o5Edges, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl <;> refine pair_good ?_ <;>
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9] <;>
      first | assumption | exact Ne.symm (by assumption)
  · simp only [o5Verts, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9] <;> assumption

/-- The hypotheses on the forbidden sets: at most one colour is forbidden at `x`, `y`, the
triangle and the good members of the four-clique; at most two at the remaining member (there is at
most one member that is not good). -/
structure o5r_Lists (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) (B : V → Finset ℕ) (good : V → Prop) :
    Prop where
  nodup : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup
  bx : (B x).card ≤ 1
  by' : (B y).card ≤ 1
  bt : ∀ t ∈ ({t₁, t₂, t₃} : Finset V), (B t).card ≤ 1
  bf : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), (B f).card ≤ 2
  bg : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), good f → (B f).card ≤ 1
  uniq : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), ∀ f' ∈ ({f₁, f₂, g₁, g₂} : Finset V),
    ¬ good f → ¬ good f' → f = f'

/-- One attempt: colours `cx`, `cy` for `x`, `y` (equal or not) work as soon as the triangle and
the four-clique have enough colours left in the union of their lists. -/
theorem o5r_attempt {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V} {B : V → Finset ℕ} {good : V → Prop}
    (h : o5r_Lists t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ B good)
    {cx cy : ℕ} (hcx : cx < 5) (hcy : cy < 5) (hx : cx ∉ B x) (hy : cy ∉ B y)
    (hT : cx = cy ∨ ∀ k < 5, k ≠ cx → k ≠ cy → ∃ t ∈ ({t₁, t₂, t₃} : Finset V), k ∉ B t)
    {S : Finset ℕ} (hS : S ⊆ range 5) (hSc : 4 ≤ S.card)
    (hSu : ∀ k ∈ S, ∃ f ∈ ({f₁, f₂, g₁, g₂} : Finset V),
      k ∉ insert (if f = f₁ ∨ f = f₂ then cx else cy) (B f)) :
    ∃ γ, o5r_Good t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ B γ := by
  classical
  have hn := h.nodup
  have hn' := h.nodup
  o5_prep hn hr
  have hT3 : ({t₁, t₂, t₃} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hn]), card_insert_of_notMem (by simp [hn]),
      card_singleton]
  have hF4 : ({f₁, f₂, g₁, g₂} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [hn]), card_insert_of_notMem (by simp [hn]),
      card_insert_of_notMem (by simp [hn]), card_singleton]
  -- the exceptional member of the four-clique
  obtain ⟨fs, hfs⟩ : ∃ fs, ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), f ≠ fs → good f := by
    by_cases hall : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), good f
    · exact ⟨f₁, fun f hf _ => hall f hf⟩
    · push Not at hall
      obtain ⟨fs, hfs, hng⟩ := hall
      refine ⟨fs, fun f hf hne => ?_⟩
      by_contra hg
      exact hne (h.uniq f hf fs hfs hg hng)
  refine o5r_assemble hn' hcx hcy hx hy ?_ ?_
  · have hA : ∀ u ∈ ({t₁, t₂, t₃} : Finset V), (insert cx (insert cy (B u))).card ≤ 3 := by
      intro u hu
      have h1 := card_insert_le cx (insert cy (B u))
      have h2 := card_insert_le cy (B u)
      have h3 := h.bt u hu
      omega
    rcases hT with rfl | hT
    · refine o5r_sdr (K := ({t₁, t₂, t₃} : Finset V))
        (A := fun u => insert cx (insert cx (B u))) t₁ (fun u hu _ => ?_) (fun hu => ?_)
        (S := range 5 \ insert cx (insert cx (B t₁))) sdiff_subset ?_ ?_
      · show (insert cx (insert cx (B u))).card + _ ≤ 6
        rw [hT3]
        have := hA u hu
        omega
      · show (insert cx (insert cx (B t₁))).card ≤ 4
        have := hA t₁ hu
        omega
      · rw [hT3]
        have h1 := le_card_sdiff (insert cx (insert cx (B t₁))) (range 5)
        rw [insert_idem, card_range] at h1
        rw [insert_idem]
        have h2 := card_insert_le cx (B t₁)
        have h3 := h.bt t₁ (by simp)
        omega
      · intro k hk
        exact ⟨t₁, by simp, (mem_sdiff.mp hk).2⟩
    · refine o5r_sdr (K := ({t₁, t₂, t₃} : Finset V))
        (A := fun u => insert cx (insert cy (B u))) t₁ (fun u hu _ => ?_) (fun hu => ?_)
        (S := range 5 \ {cx, cy}) sdiff_subset ?_ ?_
      · show (insert cx (insert cy (B u))).card + _ ≤ 6
        rw [hT3]
        have := hA u hu
        omega
      · show (insert cx (insert cy (B t₁))).card ≤ 4
        have := hA t₁ hu
        omega
      · rw [hT3]
        have h1 := le_card_sdiff ({cx, cy} : Finset ℕ) (range 5)
        rw [card_range] at h1
        have h2 : ({cx, cy} : Finset ℕ).card ≤ 2 := card_le_two
        omega
      · intro k hk
        simp only [mem_sdiff, mem_range, mem_insert, mem_singleton, not_or] at hk
        obtain ⟨t, ht, hkt⟩ := hT k hk.1 hk.2.1 hk.2.2
        refine ⟨t, ht, ?_⟩
        show k ∉ insert cx (insert cy (B t))
        simp only [mem_insert, not_or]
        exact ⟨hk.2.1, hk.2.2, hkt⟩
  · refine o5r_sdr (K := ({f₁, f₂, g₁, g₂} : Finset V))
      (A := fun u => insert (if u = f₁ ∨ u = f₂ then cx else cy) (B u)) fs
      (fun u hu hne => ?_) (fun hu => ?_) hS (by rw [hF4]; exact hSc) hSu
    · show (insert (if u = f₁ ∨ u = f₂ then cx else cy) (B u)).card + _ ≤ 6
      rw [hF4]
      have h1 := card_insert_le (if u = f₁ ∨ u = f₂ then cx else cy) (B u)
      have h2 := h.bg u hu (hfs u hu hne)
      omega
    · show (insert (if fs = f₁ ∨ fs = f₂ then cx else cy) (B fs)).card ≤ 4
      have h1 := card_insert_le (if fs = f₁ ∨ fs = f₂ then cx else cy) (B fs)
      have h2 := h.bf fs hu
      omega

/-- **List colouring of O₅.**  Either the nine vertices get a proper colouring with five colours
avoiding the forbidden sets, or one colour is forbidden at all nine vertices. -/
theorem o5r_lists {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V} {B : V → Finset ℕ} {good : V → Prop}
    (h : o5r_Lists t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ B good) :
    (∃ γ, o5r_Good t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ B γ) ∨
      ∃ d, ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, d ∈ B u := by
  classical
  have hn := h.nodup
  o5_prep hn hr
  have erase4 : ∀ d < 5, 4 ≤ ((range 5).erase d).card := by
    intro d hd
    rw [card_erase_of_mem (mem_range.mpr hd), card_range]
  by_cases hC : ∃ d < 5, ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), d ∈ B f
  · obtain ⟨d, hd5, hd⟩ := hC
    have hgd : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), good f → ∀ k ∈ B f, k = d :=
      fun f hf hg k hk => card_le_one.mp (h.bg f hf hg) k hk d (hd f hf)
    obtain ⟨fa, hfa, hfag⟩ : ∃ f, (f = f₁ ∨ f = f₂) ∧ good f := by
      by_cases h1 : good f₁
      · exact ⟨f₁, Or.inl rfl, h1⟩
      · by_cases h2 : good f₂
        · exact ⟨f₂, Or.inr rfl, h2⟩
        · exact absurd (h.uniq f₁ (by simp) f₂ (by simp) h1 h2) (by simp [hn])
    obtain ⟨ga, hga, hgag⟩ : ∃ f, (f = g₁ ∨ f = g₂) ∧ good f := by
      by_cases h1 : good g₁
      · exact ⟨g₁, Or.inl rfl, h1⟩
      · by_cases h2 : good g₂
        · exact ⟨g₂, Or.inr rfl, h2⟩
        · exact absurd (h.uniq g₁ (by simp) g₂ (by simp) h1 h2) (by simp [hn])
    have hfaF : fa ∈ ({f₁, f₂, g₁, g₂} : Finset V) := by rcases hfa with rfl | rfl <;> simp
    have hgaF : ga ∈ ({f₁, f₂, g₁, g₂} : Finset V) := by rcases hga with rfl | rfl <;> simp
    -- the four-clique when `x` and `y` get different colours
    have four2 : ∀ cx cy : ℕ, cx ≠ cy → ∀ k ∈ (range 5).erase d,
        ∃ f ∈ ({f₁, f₂, g₁, g₂} : Finset V),
          k ∉ insert (if f = f₁ ∨ f = f₂ then cx else cy) (B f) := by
      intro cx cy hne k hk
      obtain ⟨hkd, -⟩ := mem_erase.mp hk
      by_cases hkx : k = cx
      · refine ⟨ga, hgaF, ?_⟩
        have hif : ¬ (ga = f₁ ∨ ga = f₂) := by rcases hga with rfl | rfl <;> simp [hr]
        simp only [hif, ↓reduceIte, mem_insert, not_or]
        exact ⟨fun hk' => hne (hkx.symm.trans hk'), fun hkB => hkd (hgd ga hgaF hgag k hkB)⟩
      · refine ⟨fa, hfaF, ?_⟩
        simp only [hfa, ↓reduceIte, mem_insert, not_or]
        exact ⟨hkx, fun hkB => hkd (hgd fa hfaF hfag k hkB)⟩
    by_cases hdx : d ∈ B x ∨ d ∈ B y
    · by_cases hTC : ∃ e < 5, ∀ t ∈ ({t₁, t₂, t₃} : Finset V), e ∈ B t
      · obtain ⟨e, he5, he⟩ := hTC
        have hte : ∀ k < 5, k ≠ e → ∃ t ∈ ({t₁, t₂, t₃} : Finset V), k ∉ B t :=
          fun k _ hke => ⟨t₁, by simp, fun hk =>
            hke (card_le_one.mp (h.bt t₁ (by simp)) k hk e (he t₁ (by simp)))⟩
        by_cases hex : e ∈ B x
        · by_cases hey : e ∈ B y
          · right
            have hde : d = e := by
              rcases hdx with h1 | h1
              · exact card_le_one.mp h.bx d h1 e hex
              · exact card_le_one.mp h.by' d h1 e hey
            subst hde
            refine ⟨d, fun u hu => ?_⟩
            simp only [o5Verts, mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact he _ (by simp)
            · exact he _ (by simp)
            · exact he _ (by simp)
            · exact hex
            · exact hey
            · exact hd _ (by simp)
            · exact hd _ (by simp)
            · exact hd _ (by simp)
            · exact hd _ (by simp)
          · left
            obtain ⟨cx, hcx5, hcx⟩ := o5r_fresh (A := insert e (B x)) (by
              have := card_insert_le e (B x)
              have := h.bx
              omega)
            rw [mem_insert, not_or] at hcx
            exact o5r_attempt h hcx5 he5 hcx.2 hey (Or.inr fun k hk _ hke => hte k hk hke)
              (erase_subset _ _) (erase4 d hd5) (four2 cx e hcx.1)
        · left
          obtain ⟨cy, hcy5, hcy⟩ := o5r_fresh (A := insert e (B y)) (by
            have := card_insert_le e (B y)
            have := h.by'
            omega)
          rw [mem_insert, not_or] at hcy
          exact o5r_attempt h he5 hcy5 hex hcy.2 (Or.inr fun k hk hke _ => hte k hk hke)
            (erase_subset _ _) (erase4 d hd5) (four2 e cy (Ne.symm hcy.1))
      · left
        push Not at hTC
        obtain ⟨cx, hcx5, hcx⟩ := o5r_fresh (A := B x) (by
          have := h.bx
          omega)
        obtain ⟨cy, hcy5, hcy⟩ := o5r_fresh (A := insert cx (B y)) (by
          have := card_insert_le cx (B y)
          have := h.by'
          omega)
        rw [mem_insert, not_or] at hcy
        exact o5r_attempt h hcx5 hcy5 hcx hcy.2 (Or.inr fun k hk _ _ => hTC k hk)
          (erase_subset _ _) (erase4 d hd5) (four2 cx cy (Ne.symm hcy.1))
    · left
      push Not at hdx
      refine o5r_attempt h hd5 hd5 hdx.1 hdx.2 (Or.inl rfl) (erase_subset _ _) (erase4 d hd5) ?_
      intro k hk
      refine ⟨fa, hfaF, ?_⟩
      rw [ite_self, mem_insert, not_or]
      exact ⟨(mem_erase.mp hk).1, fun hkB => (mem_erase.mp hk).1 (hgd fa hfaF hfag k hkB)⟩
  · left
    push Not at hC
    obtain ⟨d₀, hd5, hd₀⟩ := o5r_fresh (A := B x ∪ B y) (by
      have := card_union_le (B x) (B y)
      have := h.bx
      have := h.by'
      omega)
    rw [mem_union, not_or] at hd₀
    refine o5r_attempt h hd5 hd5 hd₀.1 hd₀.2 (Or.inl rfl) (erase_subset _ _) (erase4 d₀ hd5) ?_
    intro k hk
    obtain ⟨hkd, hk5⟩ := mem_erase.mp hk
    obtain ⟨f, hf, hkf⟩ := hC k (mem_range.mp hk5)
    refine ⟨f, hf, ?_⟩
    rw [ite_self, mem_insert, not_or]
    exact ⟨hkd, hkf⟩

/-! ### Part B: the nine vertices inside `E` -/

/-- The edges of `E` through `u` that are not in `O`: the *extra* edges at `u`. -/
def o5r_xt (E O : Finset (Finset V)) (u : V) : Finset (Finset V) :=
  E.filter fun g => u ∈ g ∧ g ∉ O

theorem o5r_mem_xt {E O : Finset (Finset V)} {u : V} {g : Finset V} :
    g ∈ o5r_xt E O u ↔ g ∈ E ∧ u ∈ g ∧ g ∉ O := by
  simp [o5r_xt]

section PartB

variable {E : Finset (Finset V)} {X : Finset V} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}

local notation "𝒩" => o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
local notation "𝒪" => o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂

theorem o5r_T_sub {t : V} (ht : t ∈ ({t₁, t₂, t₃} : Finset V)) : t ∈ 𝒩 := by
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> simp [o5Verts]

theorem o5r_F_sub {f : V} (hf : f ∈ ({f₁, f₂, g₁, g₂} : Finset V)) : f ∈ 𝒩 := by
  simp only [mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> simp [o5Verts]

theorem o5r_x_mem : x ∈ 𝒩 := by simp [o5Verts]

theorem o5r_y_mem : y ∈ 𝒩 := by simp [o5Verts]

omit [DecidableEq V] in
theorem o5r_xy (hn : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup) : x ≠ y := by
  o5_prep hn hr
  simp [hn]

/-- A triangle vertex is adjacent to `x` and to `y`. -/
theorem o5r_adjT (hn : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup) (hs : 𝒪 ⊆ E) {t : V}
    (ht : t ∈ ({t₁, t₂, t₃} : Finset V)) : OAdj E t x ∧ OAdj E t y := by
  o5_prep hn hr
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;>
    exact ⟨⟨by simp [hn], by rw [pair_comm]; exact hs (by simp [o5Edges])⟩,
      ⟨by simp [hn], by rw [pair_comm]; exact hs (by simp [o5Edges])⟩⟩

/-- A vertex of the four-clique is adjacent to `x` or to `y`, and is neither. -/
theorem o5r_adjF (hn : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup) (hs : 𝒪 ⊆ E) {f : V}
    (hf : f ∈ ({f₁, f₂, g₁, g₂} : Finset V)) : (OAdj E f x ∨ OAdj E f y) ∧ f ≠ x ∧ f ≠ y := by
  o5_prep hn hr
  simp only [mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨Or.inl ⟨by simp [hr], by rw [pair_comm]; exact hs (by simp [o5Edges])⟩,
      by simp [hr], by simp [hr]⟩
  · exact ⟨Or.inl ⟨by simp [hr], by rw [pair_comm]; exact hs (by simp [o5Edges])⟩,
      by simp [hr], by simp [hr]⟩
  · exact ⟨Or.inr ⟨by simp [hr], by rw [pair_comm]; exact hs (by simp [o5Edges])⟩,
      by simp [hr], by simp [hr]⟩
  · exact ⟨Or.inr ⟨by simp [hr], by rw [pair_comm]; exact hs (by simp [o5Edges])⟩,
      by simp [hr], by simp [hr]⟩

/-- The four-clique is a clique. -/
theorem o5r_adjFF (hs : 𝒪 ⊆ E) {f f' : V} (hf : f ∈ ({f₁, f₂, g₁, g₂} : Finset V))
    (hf' : f' ∈ ({f₁, f₂, g₁, g₂} : Finset V)) (hne : f ≠ f') : OAdj E f f' := by
  refine ⟨hne, ?_⟩
  simp only [mem_insert, mem_singleton] at hf hf'
  rcases hf with rfl | rfl | rfl | rfl <;> rcases hf' with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | exact hs (by simp [o5Edges, pair_comm])

/-- A vertex of the component is removable in both hypergraphs and lies outside `X`. -/
theorem o5r_base (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V} (hu : u ∈ 𝒩) :
    Rem (inside E (verts E \ X)) 4 u ∧ u ∉ X ∧ Rem E 5 u := by
  have hr := hO.rem hX.exR u hu
  have h4 := hX.ctx.four_le hr
  obtain ⟨e, he, hue⟩ := mem_verts.mp
    ((hdeg_pos_iff (E := inside E (verts E \ X)) (v := u)).mp (by omega))
  exact ⟨hr, (mem_sdiff.mp ((mem_inside.mp he).2 hue)).2, hX.remJ u hr⟩

theorem o5r_sub (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : 𝒪 ⊆ E :=
  hO.sub.trans (inside_subset _ _)

/-- The degree in `E` is the degree in the component plus the number of extra edges. -/
theorem o5r_hdeg (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V}
    (hu : u ∈ 𝒩) :
    hdeg E u = hdeg (inside E (verts E \ X)) u + (o5r_xt E 𝒪 u).card := by
  classical
  unfold hdeg o5r_xt
  have h1 : (inside E (verts E \ X)).filter (fun g => u ∈ g)
      = (E.filter fun g => u ∈ g).filter fun g => g ∈ 𝒪 := by
    ext g
    simp only [mem_filter, mem_inside]
    constructor
    · rintro ⟨⟨hg, hsub⟩, hug⟩
      exact ⟨⟨hg, hug⟩, hO.comp g (mem_inside.mpr ⟨hg, hsub⟩) ⟨u, hug, hu⟩⟩
    · rintro ⟨⟨hg, hug⟩, hgO⟩
      exact ⟨⟨hg, (mem_inside.mp (hO.sub hgO)).2⟩, hug⟩
  have h2 : (E.filter fun g => u ∈ g ∧ g ∉ 𝒪)
      = (E.filter fun g => u ∈ g).filter fun g => g ∉ 𝒪 := by
    ext g
    simp only [mem_filter, and_assoc]
  rw [h1, h2]
  exact (card_filter_add_card_filter_not (s := E.filter fun g => u ∈ g)
    (p := fun g => g ∈ 𝒪)).symm

/-- An edge through `u` whose other members lie in `X` is an extra edge. -/
theorem o5r_edge_xt (hM : MHyp E) (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V}
    {e : Finset V} (he : e ∈ E) (hue : u ∈ e) (heX : e.erase u ⊆ X) : e ∈ o5r_xt E 𝒪 u := by
  refine o5r_mem_xt.mpr ⟨he, hue, fun heO => ?_⟩
  obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e he) hue
  exact (o5r_base hX hO (o5Edges_sub heO hp1)).2.1 (heX (mem_erase.mpr ⟨hp2, hp1⟩))

/-- The unique extra edge at a vertex with one extra edge has its other members in `X`. -/
theorem o5r_tail (hM : MHyp E) (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V} (hu : u ∈ 𝒩)
    (h1 : (o5r_xt E 𝒪 u).card = 1) {g : Finset V} (hg : g ∈ o5r_xt E 𝒪 u) : g.erase u ⊆ X := by
  obtain ⟨e, he, hue, heX⟩ := hX.edgeX u (o5r_base hX hO hu).1
  have := card_le_one.mp h1.le g hg e (o5r_edge_xt hM hX hO he hue heX)
  rw [this]
  exact heX

/-- `x` has degree six, one extra edge, and the other members of that edge are high. -/
theorem o5r_at_x (hM : MHyp E) (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    hdeg E x = 6 ∧ (o5r_xt E 𝒪 x).card = 1 ∧
      ∀ g ∈ o5r_xt E 𝒪 x, ∀ w ∈ g, w ≠ x → Rem E 5 w ∧ hdeg E w = 6 := by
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
theorem o5r_at_y (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    hdeg E y = 6 ∧ (o5r_xt E 𝒪 y).card = 1 := by
  obtain ⟨h6, -⟩ := hX.contact y (o5r_base hX hO o5r_y_mem).1 hO.hdeg_y
  have h3 := o5r_hdeg hO (o5r_y_mem (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (x := x) (y := y)
    (f₁ := f₁) (f₂ := f₂) (g₁ := g₁) (g₂ := g₂))
  have h5 := hO.hdeg_y
  exact ⟨h6, by omega⟩

/-- A triangle vertex has exactly one extra edge. -/
theorem o5r_card_T (hM : MHyp E) (hX : XSel E X)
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
  have h5 := le_hdeg_of_rem hM.wf hM.ncol hr5
  have h6 := hM.deg6 t hr5
  have hne : hdeg E t ≠ 6 := by
    intro h66
    obtain ⟨ax, ay⟩ := o5r_adjT hO.nodup (o5r_sub hO) ht
    exact o5r_xy hO.nodup (hM.mat t x y hr5 h66 (o5r_base hX hO o5r_x_mem).2.2
      (o5r_at_x hM hX hO).1 (o5r_base hX hO o5r_y_mem).2.2 (o5r_at_y hX hO).1 ax ay)
  omega

/-- A vertex of the four-clique has one or two extra edges; with two it is high. -/
theorem o5r_card_F (hM : MHyp E) (hX : XSel E X)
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
  have h5 := le_hdeg_of_rem hM.wf hM.ncol hr5
  have h6 := hM.deg6 f hr5
  exact ⟨by omega, fun h => by omega⟩

/-- At most one vertex of the four-clique has two extra edges. -/
theorem o5r_uniq (hM : MHyp E) (hX : XSel E X)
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
  · exact hf'x (hM.mat f f' x hr h6 hr' h6' (o5r_base hX hO o5r_x_mem).2.2
      (o5r_at_x hM hX hO).1 hadj ha)
  · exact hf'y (hM.mat f f' y hr h6 hr' h6' (o5r_base hX hO o5r_y_mem).2.2
      (o5r_at_y hX hO).1 hadj ha)

/-- A vertex of the component without exactly one extra edge lies in the four-clique. -/
theorem o5r_in_F (hM : MHyp E) (hX : XSel E X)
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
theorem o5r_one (hM : MHyp E) (hX : XSel E X)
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

end PartB

/-- The position of the nine vertices in `E`: everything the reduction uses. -/
structure o5r_Loc (E : Finset (Finset V)) (X : Finset V) (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) :
    Prop where
  hM : MHyp E
  nodup : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup
  sub : o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ ⊆ E
  notX : ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, u ∉ X
  rem : ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, Rem E 5 u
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
    Rem E 5 w ∧ hdeg E w = 6

/-- Step 1 of the reduction. -/
theorem o5r_loc {E : Finset (Finset V)} {X : Finset V} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (hM : MHyp E) (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ where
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

/-! ### Part C: the extension claim -/

open Classical in
/-- The colours blocked at `u`: some extra edge of `E₁` at `u` has all its other members of that
colour. -/
noncomputable def o5r_blocked (E₁ O : Finset (Finset V)) (c : V → ℕ) (u : V) : Finset ℕ :=
  (range 5).filter fun d => ∃ g ∈ E₁, u ∈ g ∧ g ∉ O ∧ ∀ w ∈ g, w ≠ u → c w = d

theorem o5r_mem_blocked {E₁ O : Finset (Finset V)} {c : V → ℕ} {u : V} {d : ℕ} :
    d ∈ o5r_blocked E₁ O c u ↔
      d < 5 ∧ ∃ g ∈ E₁, u ∈ g ∧ g ∉ O ∧ ∀ w ∈ g, w ≠ u → c w = d := by
  classical
  unfold o5r_blocked
  simp only [mem_filter, mem_range]

/-- There are no more blocked colours than extra edges. -/
theorem o5r_blocked_card {E E₁ O : Finset (Finset V)} {c : V → ℕ} {u : V} (hwf : WF E)
    (hE₁ : E₁ ⊆ E) : (o5r_blocked E₁ O c u).card ≤ (o5r_xt E O u).card := by
  refine (card_le_card ?_).trans (card_image_le (f := fun g => c (pick u g)))
  intro d hd
  obtain ⟨-, g, hg, hug, hgO, hall⟩ := o5r_mem_blocked.mp hd
  obtain ⟨hp1, hp2⟩ := pick_spec (hwf g (hE₁ hg)) hug
  exact mem_image.mpr ⟨g, o5r_mem_xt.mpr ⟨hE₁ hg, hug, hgO⟩, hall _ hp1 hp2⟩

section PartC

variable {E : Finset (Finset V)} {X : Finset V} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}

local notation "𝒩" => o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
local notation "𝒪" => o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂

/-- **The extension claim.**  A colouring of the edges of `E₁ ⊆ E` that avoid the nine vertices
extends to a colouring of `E₁`, unless one colour is blocked at all nine vertices. -/
theorem o5r_claim (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {E₁ : Finset (Finset V)}
    (hE₁ : E₁ ⊆ E) {c : V → ℕ} (hc : ∀ v, c v < 5)
    (hcol : ∀ e ∈ E₁, Disjoint e 𝒩 → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    HCol E₁ 5 ∨ ∃ d, ∀ u ∈ 𝒩, ∃ g ∈ E₁, u ∈ g ∧ g ∉ 𝒪 ∧ ∀ w ∈ g, w ≠ u → c w = d := by
  classical
  have hL : o5r_Lists t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ (o5r_blocked E₁ 𝒪 c)
      (fun f => (o5r_xt E 𝒪 f).card = 1) :=
    { nodup := h.nodup
      bx := (o5r_blocked_card h.hM.wf hE₁).trans h.cx.le
      by' := (o5r_blocked_card h.hM.wf hE₁).trans h.cy.le
      bt := fun t ht => (o5r_blocked_card h.hM.wf hE₁).trans (h.ct t ht).le
      bf := fun f hf => (o5r_blocked_card h.hM.wf hE₁).trans (h.cf f hf)
      bg := fun f _ hg => (o5r_blocked_card h.hM.wf hE₁).trans (le_of_eq hg)
      uniq := h.uniq }
  rcases o5r_lists hL with ⟨γ, hγ1, hγ2, hγ3⟩ | ⟨d, hd⟩
  · left
    refine ⟨fun v => if v ∈ 𝒩 then γ v else c v, fun v => ?_, fun e he => ?_⟩
    · by_cases hv : v ∈ 𝒩
      · simp only [hv, ite_true]
        exact hγ1 v
      · simp only [hv, ite_false]
        exact hc v
    · by_cases hdis : Disjoint e 𝒩
      · obtain ⟨a, ha, b, hb, hab⟩ := hcol e he hdis
        refine ⟨a, ha, b, hb, ?_⟩
        simp only [disjoint_left.mp hdis ha, disjoint_left.mp hdis hb, ite_false]
        exact hab
      · rw [not_disjoint_iff] at hdis
        obtain ⟨u, hue, huN⟩ := hdis
        by_cases heO : e ∈ 𝒪
        · obtain ⟨a, ha, b, hb, hab⟩ := hγ2 e heO
          refine ⟨a, ha, b, hb, ?_⟩
          simp only [o5Edges_sub heO ha, o5Edges_sub heO hb, ite_true]
          exact hab
        · by_cases hw : ∃ w ∈ e, w ≠ u ∧ c w ≠ γ u
          · obtain ⟨w, hwe, hwu, hcw⟩ := hw
            have hwN : w ∉ 𝒩 := fun hwN => hwu (h.one e (hE₁ he) heO w hwe u hue hwN huN)
            refine ⟨w, hwe, u, hue, ?_⟩
            simp only [hwN, huN, ite_true, ite_false]
            exact hcw
          · push Not at hw
            exact absurd (o5r_mem_blocked.mpr ⟨hγ1 u, e, he, hue, heO, hw⟩) (hγ3 u huN)
  · right
    exact ⟨d, fun u hu => (o5r_mem_blocked.mp (hd u hu)).2⟩

end PartC

/-! ### Part D: the reduced hypergraph -/

open Classical in
/-- The other members of the extra edges at the vertices with exactly one extra edge. -/
noncomputable def o5r_S (E O : Finset (Finset V)) (N : Finset V) : Finset V :=
  (verts E).filter fun s =>
    ∃ u ∈ N, (o5r_xt E O u).card = 1 ∧ ∃ g ∈ o5r_xt E O u, s ∈ g ∧ s ≠ u

theorem o5r_mem_S {E O : Finset (Finset V)} {N : Finset V} {s : V} :
    s ∈ o5r_S E O N ↔
      ∃ u ∈ N, (o5r_xt E O u).card = 1 ∧ ∃ g ∈ o5r_xt E O u, s ∈ g ∧ s ≠ u := by
  classical
  unfold o5r_S
  simp only [mem_filter, and_iff_right_iff_imp]
  rintro ⟨u, -, -, g, hg, hsg, -⟩
  exact mem_verts.mpr ⟨g, (o5r_mem_xt.mp hg).1, hsg⟩

/-- The edges of `E` that avoid `N`. -/
def o5r_Ext (E : Finset (Finset V)) (N : Finset V) : Finset (Finset V) :=
  E.filter fun e => Disjoint e N

theorem o5r_mem_Ext {E : Finset (Finset V)} {N e : Finset V} :
    e ∈ o5r_Ext E N ↔ e ∈ E ∧ Disjoint e N := by
  simp [o5r_Ext]

/-- The reduced hypergraph: the edges avoiding `N`, and the new edge `S`. -/
noncomputable def o5r_J (E O : Finset (Finset V)) (N : Finset V) : Finset (Finset V) :=
  insert (o5r_S E O N) (o5r_Ext E N)

theorem o5r_mem_J {E O : Finset (Finset V)} {N e : Finset V} :
    e ∈ o5r_J E O N ↔ e = o5r_S E O N ∨ e ∈ o5r_Ext E N := by
  simp [o5r_J]

/-- The number of edges through `s` that meet `N`. -/
def o5r_n (E : Finset (Finset V)) (N : Finset V) (s : V) : ℕ :=
  (E.filter fun e => s ∈ e ∧ ¬ Disjoint e N).card

theorem o5r_hdeg_Ext (E : Finset (Finset V)) (N : Finset V) (s : V) :
    hdeg (o5r_Ext E N) s + o5r_n E N s = hdeg E s := by
  unfold hdeg o5r_Ext o5r_n
  have h1 : (E.filter fun e => Disjoint e N).filter (fun e => s ∈ e)
      = (E.filter fun e => s ∈ e).filter fun e => Disjoint e N := by
    ext e
    simp only [mem_filter]
    tauto
  have h2 : (E.filter fun e => s ∈ e ∧ ¬ Disjoint e N)
      = (E.filter fun e => s ∈ e).filter fun e => ¬ Disjoint e N := by
    ext e
    simp only [mem_filter, and_assoc]
  rw [h1, h2]
  exact card_filter_add_card_filter_not (s := E.filter fun e => s ∈ e)
    (p := fun e => Disjoint e N)

section PartD

variable {E : Finset (Finset V)} {X : Finset V} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}

local notation "𝒩" => o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
local notation "𝒪" => o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
local notation "𝒮" => o5r_S E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) (o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
local notation "𝒥" => o5r_J E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) (o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)

/-- `S` lies inside `X`. -/
theorem o5r_S_sub_X (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {s : V} (hs : s ∈ 𝒮) : s ∈ X := by
  obtain ⟨u, hu, h1, g, hg, hsg, hsu⟩ := o5r_mem_S.mp hs
  exact h.tail u hu h1 g hg (mem_erase.mpr ⟨hsu, hsg⟩)

/-- `S` avoids the nine vertices. -/
theorem o5r_S_notN (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {s : V} (hs : s ∈ 𝒮) : s ∉ 𝒩 :=
  fun hsN => h.notX s hsN (o5r_S_sub_X h hs)

/-- If one colour is blocked at every vertex inside `E₁`, then `S` has that colour and each of
its members lies in an edge of `E₁`. -/
theorem o5r_S_mono {E₁ : Finset (Finset V)} (hE₁ : E₁ ⊆ E) {c : V → ℕ} {d : ℕ}
    (hd : ∀ u ∈ 𝒩, ∃ g ∈ E₁, u ∈ g ∧ g ∉ 𝒪 ∧ ∀ w ∈ g, w ≠ u → c w = d) {s : V} (hs : s ∈ 𝒮) :
    c s = d ∧ ∃ g ∈ E₁, s ∈ g := by
  obtain ⟨u, hu, h1, g, hg, hsg, hsu⟩ := o5r_mem_S.mp hs
  obtain ⟨g', hg', hug', hg'O, hall⟩ := hd u hu
  have heq : g = g' := card_le_one.mp h1.le g hg g' (o5r_mem_xt.mpr ⟨hE₁ hg', hug', hg'O⟩)
  subst heq
  exact ⟨hall s hsg hsu, g, hg', hsg⟩

/-- `S` has at least two members. -/
theorem o5r_two_le_S (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : 2 ≤ (𝒮).card := by
  obtain ⟨ex, hex⟩ := card_eq_one.mp h.cx
  obtain ⟨ey, hey⟩ := card_eq_one.mp h.cy
  have hexm : ex ∈ o5r_xt E 𝒪 x := by rw [hex]; exact mem_singleton_self _
  have heym : ey ∈ o5r_xt E 𝒪 y := by rw [hey]; exact mem_singleton_self _
  obtain ⟨hexE, hxex, -⟩ := o5r_mem_xt.mp hexm
  obtain ⟨heyE, hyey, -⟩ := o5r_mem_xt.mp heym
  obtain ⟨p, hp1, hp2⟩ : ∃ p, p ∈ ex ∧ p ≠ x := ⟨_, pick_spec (h.hM.wf ex hexE) hxex⟩
  obtain ⟨q, hq1, hq2⟩ : ∃ q, q ∈ ey ∧ q ≠ y := ⟨_, pick_spec (h.hM.wf ey heyE) hyey⟩
  have hxS : ∀ w ∈ ex, w ≠ x → w ∈ 𝒮 := fun w hw hwx =>
    o5r_mem_S.mpr ⟨x, o5r_x_mem, h.cx, ex, hexm, hw, hwx⟩
  have hyS : ∀ w ∈ ey, w ≠ y → w ∈ 𝒮 := fun w hw hwy =>
    o5r_mem_S.mpr ⟨y, o5r_y_mem, h.cy, ey, heym, hw, hwy⟩
  by_contra hlt
  have hS1 : (𝒮).card ≤ 1 := by omega
  have hall := card_le_one.mp hS1
  have hpS : p ∈ 𝒮 := hxS p hp1 hp2
  have hexp : ex = {x, p} := by
    ext w
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hw
      by_cases hwx : w = x
      · exact Or.inl hwx
      · exact Or.inr (hall w (hxS w hw hwx) p hpS)
    · rintro (rfl | rfl)
      · exact hxex
      · exact hp1
  have hpy : p ≠ y := fun hpy => o5r_S_notN h hpS (hpy ▸ o5r_y_mem)
  have heyp : ey = {y, p} := by
    ext w
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hw
      by_cases hwy : w = y
      · exact Or.inl hwy
      · exact Or.inr (hall w (hyS w hw hwy) p hpS)
    · rintro (rfl | rfl)
      · exact hyey
      · have hqp : q = w := hall q (hyS q hq1 hq2) w hpS
        rw [← hqp]
        exact hq1
  obtain ⟨hpr, hp6⟩ := h.high ex hexm p hp1 hp2
  have ax : OAdj E p x := ⟨hp2, by rw [pair_comm, ← hexp]; exact hexE⟩
  have ay : OAdj E p y := ⟨hpy, by rw [pair_comm, ← heyp]; exact heyE⟩
  exact o5r_xy h.nodup (h.hM.mat p x y hpr hp6 (h.rem x o5r_x_mem) h.hx6 (h.rem y o5r_y_mem)
    h.hy6 ax ay)

/-- The reduced hypergraph is well formed. -/
theorem o5r_J_wf (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : WF (𝒥) := by
  intro e he
  rcases o5r_mem_J.mp he with rfl | he
  · exact o5r_two_le_S h
  · exact h.hM.wf e (o5r_mem_Ext.mp he).1

/-- The reduced hypergraph is not 5-colourable. -/
theorem o5r_J_ncol (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : ¬ HCol (𝒥) 5 := by
  rintro ⟨c, hc1, hc2⟩
  rcases o5r_claim h (subset_refl E) hc1 (fun e he hdis =>
    hc2 e (o5r_mem_J.mpr (Or.inr (o5r_mem_Ext.mpr ⟨he, hdis⟩)))) with hcol | ⟨d, hd⟩
  · exact h.hM.ncol hcol
  · obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (o5r_mem_J.mpr (Or.inl rfl))
    exact hab ((o5r_S_mono (subset_refl E) hd ha).1.trans
      (o5r_S_mono (subset_refl E) hd hb).1.symm)

/-- The members of `S` are removable in the reduced hypergraph. -/
theorem o5r_rem_S (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {s : V} (hs : s ∈ 𝒮) :
    Rem (𝒥) 5 s := by
  have hx : HCol (del E x) 5 := h.rem x o5r_x_mem
  refine hx.mono fun e he => ?_
  obtain ⟨heJ, hse⟩ := mem_del.mp he
  rcases o5r_mem_J.mp heJ with rfl | heE
  · exact absurd hs hse
  · obtain ⟨heE', hdis⟩ := o5r_mem_Ext.mp heE
    exact mem_del.mpr ⟨heE', fun hxe => disjoint_left.mp hdis hxe o5r_x_mem⟩

/-- Removability lifts from the reduced hypergraph to `E`. -/
theorem o5r_lift (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {w : V} (hr : Rem (𝒥) 5 w) :
    Rem E 5 w := by
  by_cases hwN : w ∈ 𝒩
  · exact h.rem w hwN
  obtain ⟨c, hc1, hc2⟩ := hr
  have hsub : del E w ⊆ E := fun e he => (mem_del.mp he).1
  rcases o5r_claim h hsub hc1 (fun e he hdis => hc2 e (mem_del.mpr
    ⟨o5r_mem_J.mpr (Or.inr (o5r_mem_Ext.mpr ⟨(mem_del.mp he).1, hdis⟩)), (mem_del.mp he).2⟩))
    with hcol | ⟨d, hd⟩
  · exact hcol
  · exfalso
    have hwS : w ∉ 𝒮 := fun hw => by
      obtain ⟨-, g, hg, hwg⟩ := o5r_S_mono hsub hd hw
      exact (mem_del.mp hg).2 hwg
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (mem_del.mpr ⟨o5r_mem_J.mpr (Or.inl rfl), hwS⟩)
    exact hab ((o5r_S_mono hsub hd ha).1.trans (o5r_S_mono hsub hd hb).1.symm)

/-- A member of `S` loses at least as many edges as it gains (one). -/
theorem o5r_hdeg_S (s : V) :
    hdeg (𝒥) s + o5r_n E 𝒩 s ≤ hdeg E s + 1 := by
  have h1 : hdeg (𝒥) s ≤ hdeg (o5r_Ext E 𝒩) s + 1 := by
    unfold hdeg
    refine (card_le_card ?_).trans (card_insert_le (𝒮) _)
    intro e he
    obtain ⟨heJ, hse⟩ := mem_filter.mp he
    rcases o5r_mem_J.mp heJ with rfl | heE
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨heE, hse⟩)
  have h2 := o5r_hdeg_Ext E 𝒩 s
  omega

/-- A member of `S` lies in an edge meeting the nine vertices. -/
theorem o5r_n_pos {s : V} (hs : s ∈ 𝒮) : 1 ≤ o5r_n E 𝒩 s := by
  obtain ⟨u, hu, -, g, hg, hsg, -⟩ := o5r_mem_S.mp hs
  obtain ⟨hgE, hug, -⟩ := o5r_mem_xt.mp hg
  exact card_pos.mpr ⟨g, mem_filter.mpr ⟨hgE, hsg, not_disjoint_iff.mpr ⟨u, hug, hu⟩⟩⟩

/-- Degrees do not grow. -/
theorem o5r_hdeg_le (v : V) :
    hdeg (𝒥) v ≤ hdeg E v := by
  by_cases hv : v ∈ 𝒮
  · have h1 : hdeg (𝒥) v + o5r_n E 𝒩 v ≤ hdeg E v + 1 := o5r_hdeg_S v
    have h2 := o5r_n_pos hv
    omega
  · refine card_le_card fun e he => ?_
    obtain ⟨heJ, hve⟩ := mem_filter.mp he
    rcases o5r_mem_J.mp heJ with rfl | heE
    · exact absurd hve hv
    · exact mem_filter.mpr ⟨(o5r_mem_Ext.mp heE).1, hve⟩

/-- `S` does not have exactly two members. -/
theorem o5r_S_ne_two (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : (𝒮).card ≠ 2 := by
  intro h2
  obtain ⟨s₁, s₂, -, hS⟩ := card_eq_two.mp h2
  have hs₁ : s₁ ∈ 𝒮 := by rw [hS]; simp
  have hs₂ : s₂ ∈ 𝒮 := by rw [hS]; simp
  have hn2 : ∀ s ∈ 𝒮, o5r_n E 𝒩 s ≤ 2 := by
    intro s hs
    have h1 := le_hdeg_of_rem (o5r_J_wf h) (o5r_J_ncol h) (o5r_rem_S h hs)
    have h3 := h.hM.deg6 s (o5r_lift h (o5r_rem_S h hs))
    have h4 : hdeg (𝒥) s + o5r_n E 𝒩 s ≤ hdeg E s + 1 := o5r_hdeg_S s
    omega
  -- the five extra edges at `x`, `y` and the triangle
  have hn := h.nodup
  o5_prep hn hr
  have hP5 : ({x, y, t₁, t₂, t₃} : Finset V).card = 5 := by
    rw [card_insert_of_notMem (by simp [hn, hr]), card_insert_of_notMem (by simp [hr]),
      card_insert_of_notMem (by simp [hn]), card_insert_of_notMem (by simp [hn]),
      card_singleton]
  have hPN : ∀ u ∈ ({x, y, t₁, t₂, t₃} : Finset V), u ∈ 𝒩 := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [o5Verts]
  have hP1 : ∀ u ∈ ({x, y, t₁, t₂, t₃} : Finset V), (o5r_xt E 𝒪 u).card = 1 := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact h.cx
    · exact h.cy
    · exact h.ct _ (by simp)
    · exact h.ct _ (by simp)
    · exact h.ct _ (by simp)
  have hQ : (({x, y, t₁, t₂, t₃} : Finset V).biUnion (o5r_xt E 𝒪)).card = 5 := by
    rw [card_biUnion, sum_const_nat hP1, hP5]
    intro u hu u' hu' hne
    rw [Function.onFun, disjoint_left]
    intro g hg hg'
    obtain ⟨hgE, hug, hgO⟩ := o5r_mem_xt.mp hg
    obtain ⟨-, hug', -⟩ := o5r_mem_xt.mp hg'
    exact hne (h.one g hgE hgO u hug u' hug' (hPN u (mem_coe.mp hu)) (hPN u' (mem_coe.mp hu')))
  have hsub : ({x, y, t₁, t₂, t₃} : Finset V).biUnion (o5r_xt E 𝒪) ⊆
      (E.filter fun e => s₁ ∈ e ∧ ¬ Disjoint e 𝒩) ∪
        (E.filter fun e => s₂ ∈ e ∧ ¬ Disjoint e 𝒩) := by
    intro g hg
    obtain ⟨u, hu, hgu⟩ := mem_biUnion.mp hg
    obtain ⟨hgE, hug, -⟩ := o5r_mem_xt.mp hgu
    obtain ⟨hp1, hp2⟩ := pick_spec (h.hM.wf g hgE) hug
    have hpS : pick u g ∈ 𝒮 := o5r_mem_S.mpr ⟨u, hPN u hu, hP1 u hu, g, hgu, hp1, hp2⟩
    have hnd : ¬ Disjoint g 𝒩 := not_disjoint_iff.mpr ⟨u, hug, hPN u hu⟩
    rw [hS, mem_insert, mem_singleton] at hpS
    rcases hpS with hp | hp
    · exact mem_union_left _ (mem_filter.mpr ⟨hgE, hp ▸ hp1, hnd⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hgE, hp ▸ hp1, hnd⟩)
  have h5 := card_le_card hsub
  have h6 := card_union_le (E.filter fun e => s₁ ∈ e ∧ ¬ Disjoint e 𝒩)
    (E.filter fun e => s₂ ∈ e ∧ ¬ Disjoint e 𝒩)
  have h7 : o5r_n E 𝒩 s₁ ≤ 2 := hn2 s₁ hs₁
  have h8 : o5r_n E 𝒩 s₂ ≤ 2 := hn2 s₂ hs₂
  unfold o5r_n at h7 h8
  omega

/-- A pair-edge of the reduced hypergraph is an edge of `E`. -/
theorem o5r_pair_J (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {a b : V}
    (hab : ({a, b} : Finset V) ∈ 𝒥) : ({a, b} : Finset V) ∈ E := by
  rcases o5r_mem_J.mp hab with heq | hE
  · exfalso
    have h2 := o5r_two_le_S h
    have h3 := o5r_S_ne_two h
    have h4 : ({a, b} : Finset V).card ≤ 2 := card_le_two
    rw [heq] at h4
    omega
  · exact (o5r_mem_Ext.mp hE).1

/-- The reduced hypergraph satisfies the hypotheses of the matching theorem. -/
theorem o5r_mhyp (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : MHyp (𝒥) where
  wf := o5r_J_wf h
  ncol := o5r_J_ncol h
  exR := by
    obtain ⟨s, hs⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (o5r_two_le_S h))
    exact ⟨s, o5r_rem_S h hs⟩
  deg6 := fun v hv =>
    (o5r_hdeg_le v).trans (h.hM.deg6 v (o5r_lift h hv))
  mat := by
    intro v a b hv hv6 ha ha6 hb hb6 hva hvb
    have key : ∀ w, Rem (𝒥) 5 w → hdeg (𝒥) w = 6 → Rem E 5 w ∧ hdeg E w = 6 := by
      intro w hw hw6
      have h1 := o5r_lift h hw
      have h2 := h.hM.deg6 w h1
      have h3 : hdeg (𝒥) w ≤ hdeg E w := o5r_hdeg_le w
      exact ⟨h1, by omega⟩
    exact h.hM.mat v a b (key v hv hv6).1 (key v hv hv6).2 (key a ha ha6).1 (key a ha ha6).2
      (key b hb hb6).1 (key b hb hb6).2 ⟨hva.1, o5r_pair_J h hva.2⟩ ⟨hvb.1, o5r_pair_J h hvb.2⟩

/-- The reduced hypergraph has fewer vertices. -/
theorem o5r_verts_lt (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    (verts (𝒥)).card < (verts E).card := by
  refine card_lt_card ((ssubset_iff_of_subset ?_).mpr ⟨x, ?_, ?_⟩)
  · intro v hv
    obtain ⟨e, he, hve⟩ := mem_verts.mp hv
    rcases o5r_mem_J.mp he with rfl | he
    · obtain ⟨u, -, -, g, hg, hvg, -⟩ := o5r_mem_S.mp hve
      exact mem_verts.mpr ⟨g, (o5r_mem_xt.mp hg).1, hvg⟩
    · exact mem_verts.mpr ⟨e, (o5r_mem_Ext.mp he).1, hve⟩
  · exact mem_verts.mpr ⟨{x, t₁}, h.sub (by simp [o5Edges]), by simp⟩
  · intro hx
    obtain ⟨e, he, hxe⟩ := mem_verts.mp hx
    rcases o5r_mem_J.mp he with rfl | he
    · exact o5r_S_notN h hxe o5r_x_mem
    · exact disjoint_left.mp (o5r_mem_Ext.mp he).2 hxe o5r_x_mem

end PartD

section Main

variable {E : Finset (Finset V)}

/-- **The O₅ case (§4.2).**  With the choice `X` of §4.1, the hypergraph inside
`verts E \ X` has no `O₅` component. -/
theorem o5_reduction (hM : MHyp E) (hK6 : ¬ HasK6 E) (IH : IHyp E) {X : Finset V}
    (hX : XSel E X) (hO : HasO5 (inside E (verts E \ X))) : False := by
  obtain ⟨t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂, hO5⟩ := hO
  have h := o5r_loc hM hX hO5
  obtain ⟨Q, hQ6, hQ⟩ := IH _ (o5r_verts_lt h) (o5r_mhyp h)
  exact hK6 ⟨Q, hQ6, fun u hu v hv huv => o5r_pair_J h (hQ u hu v hv huv)⟩

end Main

end BK9.Hyper
