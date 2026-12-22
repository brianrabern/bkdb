import FourthMatching
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Finite bipartite multigraph edge colouring (A353 v2, X §1)

Use edge labels, so different edges may have the same two ends. Double the
graph, reversing the two sides in its copy, and fill each deficit by edges
between corresponding vertices. A regular graph splits into perfect matchings.
The colours in this module are the natural numbers strictly below the bound.
-/

namespace BK9.V3.Requests
open Finset

variable {I V L R : Type*}

/-- Distinct edges at either endpoint receive distinct colours. -/
structure EdgeColouring (E : Finset I) (left : I → L) (right : I → R)
    (k : ℕ) (c : I → ℕ) : Prop where
  bound : ∀ e ∈ E, c e < k
  unique : ∀ e ∈ E, ∀ f ∈ E, c e = c f → left e = left f ∨ right e = right f → e = f

variable {E M : Finset I} {left : I → L} {right : I → R} {k : ℕ} {c : I → ℕ}

/-- An extra colour for a matching, including a preassigned matching. -/
theorem EdgeColouring.add_matching [DecidableEq I]
    (h : EdgeColouring (E \ M) left right k c)
    (hl : Set.InjOn left M) (hr : Set.InjOn right M) :
    EdgeColouring E left right (k+1) (fun e => if e ∈ M then k else c e) := by
  constructor
  · intro e he
    split
    · exact Nat.lt_succ_self k
    · exact Nat.lt_succ_of_lt (h.bound _ (mem_sdiff.mpr ⟨he, by assumption⟩))
  · intro e he f hf eq adj
    by_cases h₁ : e ∈ M <;> by_cases h₂ : f ∈ M <;> simp only [h₁, h₂, ↓reduceIte] at eq
    · exact adj.elim (hl h₁ h₂) (hr h₁ h₂)
    · exact ((h.bound f (mem_sdiff.mpr ⟨hf, h₂⟩)).ne eq.symm).elim
    · exact ((h.bound e (mem_sdiff.mpr ⟨he, h₁⟩)).ne eq).elim
    · exact h.unique e (mem_sdiff.mpr ⟨he, h₁⟩) f (mem_sdiff.mpr ⟨hf, h₂⟩) eq adj

variable [DecidableEq V]

/-- The degree drops by exactly one after deleting a matching covering this side. -/
private theorem degree_drop [DecidableEq I] {a : I → V} (sub : M ⊆ E)
    (inj : Set.InjOn a M) (hit : ∀ x, ∃ e ∈ M, a e = x)
    (reg : ∀ x, edgeDegree E a x = k+1) (x : V) :
    edgeDegree (E \ M) a x = k := by
  obtain ⟨e, he, hx⟩ := hit x
  have one : (M.filter fun i => a i = x).card = 1 := by
    refine card_eq_one.mpr ⟨e, ?_⟩
    ext i
    rw [mem_filter, mem_singleton]
    constructor
    · exact fun ⟨hi, eq⟩ => inj hi he (eq.trans hx.symm)
    · rintro rfl
      exact ⟨he, hx⟩
  have diff : (E \ M).filter (fun i => a i = x) =
      E.filter (fun i => a i = x) \ M.filter (fun i => a i = x) := by
    ext i
    simp only [mem_filter, mem_sdiff]
    tauto
  have eq := card_sdiff_add_card_eq_card (filter_subset_filter (fun i => a i = x) sub)
  rw [← diff, one] at eq
  exact Nat.add_right_cancel (eq.trans (reg x))

/-- Positive regular degree implies a perfect matching by finite Hall. -/
private theorem perfect [Finite V] (E : Finset I) (a b : I → V)
    (ha : ∀ x, edgeDegree E a x = k+1) (hb : ∀ y, edgeDegree E b y = k+1) :
    ∃ M ⊆ E, Set.InjOn a M ∧ Set.InjOn b M ∧
      (∀ x, ∃ e ∈ M, a e = x) ∧ ∀ y, ∃ e ∈ M, b e = y := by
  classical
  let := Fintype.ofFinite V
  let offer (x : V) := (E.filter fun e => a e = x).image b
  have hall (S : Finset V) : S.card ≤ (S.biUnion offer).card := by
    let F := E.filter fun e => a e ∈ S
    have count : F.card = S.card * (k+1) := by
      unfold F
      unfold edgeDegree at ha
      rw [← sum_card_fiberwise_eq_card_filter, sum_const_nat (fun x _ => ha x)]
    have maps : Set.MapsTo b ↑F ↑(S.biUnion offer) := by
      intro e he
      obtain ⟨heE, heS⟩ := mem_filter.mp he
      exact mem_biUnion.mpr ⟨a e, heS, mem_image_of_mem _ (mem_filter.mpr ⟨heE, rfl⟩)⟩
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [← count, card_eq_sum_card_fiberwise maps]
    refine sum_le_card_nsmul _ _ (k+1) ?_
    intro y _
    exact (card_le_card (filter_subset_filter _ (show F ⊆ E from filter_subset ..))).trans
      (hb y).le
  obtain ⟨f, inj, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' offer).mp hall
  choose p hp bp using fun x => mem_image.mp (h x)
  have ap x := (mem_filter.mp (hp x)).2
  refine ⟨univ.image p, image_subset_iff.mpr (fun x _ => (mem_filter.mp (hp x)).1), ?_, ?_, ?_, ?_⟩
  · intro e he e' he' eq
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    obtain ⟨y, _, rfl⟩ := mem_image.mp he'
    exact congrArg p ((ap x).symm.trans (eq.trans (ap y)))
  · intro e he e' he' eq
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    obtain ⟨y, _, rfl⟩ := mem_image.mp he'
    exact congrArg p (inj ((bp x).symm.trans (eq.trans (bp y))))
  · exact fun x => ⟨p x, mem_image_of_mem _ (mem_univ x), ap x⟩
  · intro y
    obtain ⟨x, rfl⟩ := Finite.surjective_of_injective inj y
    exact ⟨p x, mem_image_of_mem _ (mem_univ x), bp x⟩

private theorem regular_colouring [Finite V] (E : Finset I) (a b : I → V) (k : ℕ)
    (ha : ∀ x, edgeDegree E a x = k) (hb : ∀ y, edgeDegree E b y = k) :
    ∃ c, EdgeColouring E a b k c := by
  classical
  induction k generalizing E with
  | zero =>
    have void (e) (he : e ∈ E) : False := by
      have pos : 0 < edgeDegree E a (a e) := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
      rw [ha] at pos
      exact (Nat.lt_irrefl _ pos)
    exact ⟨fun _ => 0, fun e he => (void e he).elim, fun e he => (void e he).elim⟩
  | succ k ih =>
    obtain ⟨M, sub, ia, ib, ca, cb⟩ := perfect E a b ha hb
    obtain ⟨c, hc⟩ := ih (E \ M) (degree_drop sub ia ca ha) (degree_drop sub ib cb hb)
    exact ⟨_, hc.add_matching ia ib⟩

/-- Degrees add when edge sets are joined using disjoint labels. -/
theorem edgeDegree_disjSum {J : Type*} (F : Finset I) (G : Finset J)
    (a : I → V) (b : J → V) (x : V) :
    edgeDegree (F.disjSum G) (Sum.elim a b) x = edgeDegree F a x + edgeDegree G b x := by
  simp only [edgeDegree, card_filter, sum_disjSum, Sum.elim_inl, Sum.elim_inr]
  rfl

private theorem degree_fill [Fintype V] (d : V → ℕ) (v : V) :
    edgeDegree (univ.sigma (fun x => range (d x))) (Sigma.fst : (Σ _ : V, ℕ) → V) v = d v := by
  rw [edgeDegree, card_filter, sum_sigma]
  have h (x : V) : (∑ _ ∈ range (d x), if x = v then 1 else 0) =
      if x = v then d x else 0 := by
    by_cases hx : x = v <;> simp [hx]
  simp only [h, sum_ite_eq', mem_univ, ↓reduceIte]

variable [DecidableEq L] [DecidableEq R]

/-- The edge-colouring theorem for finite bipartite multigraphs. The matching
proof above applies after adjoining a reversed copy and filling all deficits. -/
theorem bipartite_edge_colouring [Finite L] [Finite R]
    (E : Finset I) (left : I → L) (right : I → R) (k : ℕ)
    (hl : ∀ x, edgeDegree E left x ≤ k) (hr : ∀ y, edgeDegree E right y ≤ k) :
    ∃ c, EdgeColouring E left right k c := by
  let := Fintype.ofFinite L
  let := Fintype.ofFinite R
  let a : I ⊕ I → L ⊕ R := Sum.elim (Sum.inl ∘ left) (Sum.inr ∘ right)
  let b : I ⊕ I → L ⊕ R := Sum.elim (Sum.inr ∘ right) (Sum.inl ∘ left)
  let G := E.disjSum E
  let d : L ⊕ R → ℕ := Sum.elim (edgeDegree E left) (edgeDegree E right)
  have bound (v) : d v ≤ k := by cases v with
    | inl x => exact hl x
    | inr y => exact hr y
  have ha (v) : edgeDegree G a v = d v := by
    unfold G a
    rw [edgeDegree_disjSum]
    cases v <;> simp [edgeDegree, d]
  have hb (v) : edgeDegree G b v = d v := by
    unfold G b
    rw [edgeDegree_disjSum]
    cases v <;> simp [edgeDegree, d]
  let D := univ.sigma (α := fun _ : L ⊕ R => ℕ) (fun v => range (k - d v))
  have regular (p : I ⊕ I → L ⊕ R) (hp : ∀ v, edgeDegree G p v = d v) (v) :
      edgeDegree (G.disjSum D) (Sum.elim p Sigma.fst) v = k := by
    unfold D
    rw [edgeDegree_disjSum, hp, degree_fill, Nat.add_sub_of_le (bound v)]
  obtain ⟨c, hc⟩ := regular_colouring _ _ _ k (regular a ha) (regular b hb)
  let embed (e : I) := (Sum.inl (Sum.inl e : I ⊕ I) : (I ⊕ I) ⊕ (Σ _ : L ⊕ R, ℕ))
  have mem (e) (he : e ∈ E) : embed e ∈ G.disjSum D :=
    inl_mem_disjSum.mpr (inl_mem_disjSum.mpr he)
  refine ⟨c ∘ embed, fun e he => hc.bound _ (mem e he), ?_⟩
  intro e he f hf eq adj
  have same := hc.unique _ (mem e he) _ (mem f hf) eq
    (adj.imp (congrArg Sum.inl) (congrArg Sum.inr))
  exact Sum.inl.inj (Sum.inl.inj same)

omit [DecidableEq L] [DecidableEq R] in
theorem EdgeColouring.flip (h : EdgeColouring E left right k c) :
    EdgeColouring E right left k c :=
  ⟨h.bound, fun e he f hf eq adj => h.unique e he f hf eq adj.symm⟩

omit [DecidableEq R] in
theorem EdgeColouring.distinct_left (h : EdgeColouring E left right k c) (x : L) :
    Set.InjOn c ↑(E.filter fun e => left e = x) := by
  intro e he f hf eq
  obtain ⟨heE, heL⟩ := mem_filter.mp he
  obtain ⟨hfE, hfL⟩ := mem_filter.mp hf
  exact h.unique e heE f hfE eq (.inl (heL.trans hfL.symm))

omit [DecidableEq R] in
/-- At a vertex with full degree, its incident colours form a permutation of the palette. -/
theorem EdgeColouring.full_left (h : EdgeColouring E left right k c)
    {x : L} (full : edgeDegree E left x = k) :
    (E.filter fun e => left e = x).image c = range k := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun e he => mem_range.mpr (h.bound e (mem_filter.mp he).1)
  · rw [card_image_of_injOn (h.distinct_left x), card_range]
    exact full.ge

omit [DecidableEq L] in
theorem EdgeColouring.full_right (h : EdgeColouring E left right k c)
    {y : R} (full : edgeDegree E right y = k) :
    (E.filter fun e => right e = y).image c = range k :=
  h.flip.full_left full

/-- A353 v2 X §1. Colour four is indexed by 3 in the palette `range 4`. -/
theorem prescribed_four_colouring [Finite L] [Finite R]
    (E : Finset I) (left : I → L) (right : I → R) (P : Finset I)
    (four : ∀ x, edgeDegree E left x = 4)
    (three : ∀ y, edgeDegree E right y ≤ 3)
    (inside : P ⊆ E) (distinct : Set.InjOn left P)
    (leaf : ∀ e ∈ P, edgeDegree E right (right e) = 1) :
    ∃ c, EdgeColouring E left right 4 c ∧ (∀ e ∈ P, c e = 3) ∧
      ∀ x, (E.filter fun e => left e = x).image c = range 4 := by
  classical
  obtain ⟨M, h⟩ := exists_fourth_matching E left right P four three inside distinct leaf
  obtain ⟨c, hc⟩ := bipartite_edge_colouring (E \ M) left right 3
    (fun x => (h.residual_left x).le) h.residual_right
  have all := hc.add_matching h.left_inj h.right_inj
  exact ⟨_, all, fun e he => ite_eq_left (h.contains he), fun x => all.full_left (four x)⟩

/-- Two reserved private edges at different groups can be given the same colour. -/
theorem private_pair_colouring [Finite L] [Finite R]
    (E : Finset I) (left : I → L) (right : I → R)
    (four : ∀ x, edgeDegree E left x = 4) (three : ∀ y, edgeDegree E right y ≤ 3)
    {a b : I} (ha : a ∈ E) (hb : b ∈ E) (diff : left a ≠ left b)
    (la : edgeDegree E right (right a) = 1) (lb : edgeDegree E right (right b) = 1) :
    ∃ c, EdgeColouring E left right 4 c ∧ c a = c b ∧
      ∀ x, (E.filter fun e => left e = x).image c = range 4 := by
  classical
  have sub : ({a, b} : Finset I) ⊆ E := insert_subset ha (singleton_subset_iff.mpr hb)
  have distinct : Set.InjOn left (↑({a, b} : Finset I)) := by
    intro i hi j hj eq
    simp only [mem_coe, mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | rfl | contradiction | exact (diff eq.symm).elim
  have leaf : ∀ e ∈ ({a, b} : Finset I), edgeDegree E right (right e) = 1 := by
    intro e he
    rcases mem_insert.mp he with rfl | h
    · exact la
    · exact (mem_singleton.mp h).symm ▸ lb
  obtain ⟨c, hc, fixed, perm⟩ :=
    prescribed_four_colouring E left right _ four three sub distinct leaf
  exact ⟨c, hc, (fixed a (by simp)).trans (fixed b (by simp)).symm, perm⟩

end BK9.V3.Requests
