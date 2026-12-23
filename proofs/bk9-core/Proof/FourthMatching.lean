import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Prescribing the fourth colour (A350 §1)

An edge is a label in `E` with endpoints `left e` and `right e`. Distinct
labels may have identical endpoints. A prescribed edge must have a private
right endpoint, meaning a right vertex of degree one in the original graph.
-/

namespace BK9.V3.Requests

open Finset

variable {I L R : Type*}

/-- Degree at one endpoint, counting all edge labels including parallel ones. -/
def edgeDegree {V : Type*} [DecidableEq V] (E : Finset I) (endpoint : I → V) (v : V) : ℕ :=
  (E.filter fun e => endpoint e = v).card

variable [DecidableEq L] [DecidableEq R]
variable (E : Finset I) (left : I → L) (right : I → R)

/-- Choose distinct right neighbours for the left vertices satisfying `free`.
Counting edge labels gives four per left vertex and at most three per right. -/
private theorem free_neighbours [Finite L] (free : L → Prop)
    (four : ∀ x, edgeDegree E left x = 4)
    (three : ∀ y, edgeDegree E right y ≤ 3) :
    ∃ f : {x // free x} → R, Function.Injective f ∧
      ∀ x, ∃ e ∈ E, left e = x.val ∧ right e = f x := by
  let offer (x : {x // free x}) := (E.filter fun e => left e = x.val).image right
  have hall (T : Finset {x // free x}) : T.card ≤ (T.biUnion offer).card := by
    let S := T.image Subtype.val
    let F := E.filter fun e => left e ∈ S
    have count : F.card = T.card * 4 := by
      unfold F
      unfold edgeDegree at four
      rw [← sum_card_fiberwise_eq_card_filter, sum_const_nat (fun x _ => four x)]
      exact congrArg (· * 4) (card_image_of_injective T Subtype.val_injective)
    have maps : Set.MapsTo right (↑F) (↑(T.biUnion offer)) := by
      intro e he
      obtain ⟨heE, heS⟩ := mem_filter.mp he
      obtain ⟨x, hx, eq⟩ := mem_image.mp heS
      exact mem_biUnion.mpr ⟨x, hx, mem_image_of_mem _ (mem_filter.mpr ⟨heE, eq.symm⟩)⟩
    have bound : F.card ≤ (T.biUnion offer).card * 3 := by
      rw [card_eq_sum_card_fiberwise maps]
      refine sum_le_card_nsmul _ _ 3 ?_
      intro y _
      exact (card_le_card (filter_subset_filter _ (show F ⊆ E from filter_subset ..))).trans
        (three y)
    omega
  obtain ⟨f, inj, hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' offer).mp hall
  refine ⟨f, inj, fun x => ?_⟩
  obtain ⟨e, he, eq⟩ := mem_image.mp (hit x)
  exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, eq⟩

variable (prescribed : Finset I)

/-- An edge choice indexed by *all* left vertices. No free vertex can use a
prescribed right endpoint, since its unique edge has a prescribed left end. -/
theorem exists_fourth_choice [Finite L]
    (four : ∀ x, edgeDegree E left x = 4)
    (three : ∀ y, edgeDegree E right y ≤ 3)
    (inside : prescribed ⊆ E)
    (distinct : Set.InjOn left prescribed)
    (leaf : ∀ e ∈ prescribed, edgeDegree E right (right e) = 1) :
    ∃ pick : L → I, (∀ x, pick x ∈ E) ∧ (∀ x, left (pick x) = x) ∧
      Function.Injective (fun x => right (pick x)) ∧
      ∀ e ∈ prescribed, pick (left e) = e := by
  classical
  let free (x : L) := x ∉ prescribed.image left
  obtain ⟨f, inj, hit⟩ := free_neighbours E left right free four three
  have choices (x : L) : ∃ e ∈ E, left e = x ∧
      (x ∈ prescribed.image left → e ∈ prescribed) ∧
      (∀ h : free x, right e = f ⟨x, h⟩) := by
    by_cases hx : x ∈ prescribed.image left
    · obtain ⟨e, he, eq⟩ := mem_image.mp hx
      exact ⟨e, inside he, eq, fun _ => he, fun h => (h hx).elim⟩
    · obtain ⟨e, he, l, r⟩ := hit ⟨x, hx⟩
      exact ⟨e, he, l, fun h => (hx h).elim, fun _ => r⟩
  choose pick mem l fixed r using choices
  refine ⟨pick, mem, l, ?_, ?_⟩
  · have unique (x y : L) (hx : x ∈ prescribed.image left)
        (eq : right (pick x) = right (pick y)) : x = y := by
      have one := card_le_one.mp (leaf _ (fixed x hx)).le
      have same : pick x = pick y := one _ (mem_filter.mpr ⟨mem x, rfl⟩)
        _ (mem_filter.mpr ⟨mem y, eq.symm⟩)
      exact (l x).symm.trans ((congrArg left same).trans (l y))
    intro x y eq
    by_cases hx : x ∈ prescribed.image left
    · exact unique x y hx eq
    by_cases hy : y ∈ prescribed.image left
    · exact (unique y x hy eq.symm).symm
    exact congrArg Subtype.val (inj ((r x hx).symm.trans (eq.trans (r y hy))))
  · intro e he
    exact distinct (fixed _ (mem_image_of_mem _ he)) he (l _)

variable [DecidableEq I]

/-- Colour the edges of `M` with the fourth colour. The residual edge set
`E \\ M` has maximum degree at most three on each side. -/
structure FourthMatching (M : Finset I) : Prop where
  contains : prescribed ⊆ M
  subset : M ⊆ E
  left_inj : Set.InjOn left M
  right_inj : Set.InjOn right M
  covers : ∀ x, edgeDegree M left x = 1
  residual_left : ∀ x, edgeDegree (E \ M) left x = 3
  residual_right : ∀ y, edgeDegree (E \ M) right y ≤ 3

/-- A350 §1. A prescribed matching of private edges extends to a full fourth
colour class. Every left vertex loses one edge, including the prescribed ones. -/
theorem exists_fourth_matching [Finite L]
    (four : ∀ x, edgeDegree E left x = 4)
    (three : ∀ y, edgeDegree E right y ≤ 3)
    (inside : prescribed ⊆ E)
    (distinct : Set.InjOn left prescribed)
    (leaf : ∀ e ∈ prescribed, edgeDegree E right (right e) = 1) :
    ∃ M, FourthMatching E left right prescribed M := by
  let := Fintype.ofFinite L
  obtain ⟨pick, mem, l, inj, fixed⟩ :=
    exists_fourth_choice E left right prescribed four three inside distinct leaf
  let M := univ.image pick
  have sub : M ⊆ E := by
    intro e he
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    exact mem x
  have covers (x : L) : edgeDegree M left x = 1 := by
    apply card_eq_one.mpr
    refine ⟨pick x, ?_⟩
    ext e
    constructor
    · intro h
      obtain ⟨he, eq⟩ := mem_filter.mp h
      obtain ⟨y, _, rfl⟩ := mem_image.mp he
      exact mem_singleton.mpr (congrArg pick ((l y).symm.trans eq))
    · intro h
      obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), l x⟩
  refine ⟨M, ?_, sub, ?_, ?_, covers, ?_, ?_⟩
  · intro e he
    exact mem_image.mpr ⟨left e, mem_univ _, fixed e he⟩
  · intro e he e' he' eq
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    obtain ⟨y, _, rfl⟩ := mem_image.mp he'
    exact congrArg pick ((l x).symm.trans (eq.trans (l y)))
  · intro e he e' he' eq
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    obtain ⟨y, _, rfl⟩ := mem_image.mp he'
    exact congrArg pick (inj eq)
  · intro x
    have diff : (E \ M).filter (fun e => left e = x) =
        E.filter (fun e => left e = x) \ M.filter (fun e => left e = x) := by
      ext e
      simp only [mem_filter, mem_sdiff]
      tauto
    have eq := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => left e = x) sub)
    rw [← diff] at eq
    change edgeDegree (E \ M) left x + edgeDegree M left x = edgeDegree E left x at eq
    rw [covers, four] at eq
    omega
  · intro y
    exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (three y)

end BK9.V3.Requests
