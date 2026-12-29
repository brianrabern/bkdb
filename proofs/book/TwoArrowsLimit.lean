import OneArrow

/-! # Why two ordinary inequalities are insufficient

Two disjoint triples are both rainbow in each of three cyclic alignments.
A fixed edge between two distinct entries excludes at most one alignment.
-/
namespace ThreeEdges.Arrows
open Finset

abbrev Place := Bool × Fin 3

def shift (s : Fin 3) (x : Place) : Fin 3 := if x.1 then x.2 + s else x.2

private theorem unique_shift : ∀ x y : Place, x ≠ y → ∀ i j : Fin 3,
    shift i x = shift i y → shift j x = shift j y → i = j := by decide

private theorem one (x y : Place) (n : x ≠ y) :
    (univ.filter fun i => shift i x = shift i y).card ≤ 1 :=
  card_le_one.mpr fun _ a _ b => unique_shift _ _ n _ _ (mem_filter.mp a).2 (mem_filter.mp b).2

/-- Any two loopless arrows on the six entries admit the same three
distinct colours in both rows. With four colours the two lows would
then have the same singleton list. -/
theorem two_survive (x y u v : Place) (n : x ≠ y) (m : u ≠ v) :
    ∃ c : Place → Fin 3, c x ≠ c y ∧ c u ≠ c v ∧
      ∀ b : Bool, Function.Bijective (fun j => c (b,j)) := by
  let A := univ.filter fun i => shift i x = shift i y
  let B := univ.filter fun i => shift i u = shift i v
  have t : (A ∪ B).card ≤ 2 :=
    (card_union_le ..).trans (Nat.add_le_add (one _ _ n) (one _ _ m))
  obtain ⟨i,out⟩ : ∃ i, i ∉ A ∪ B := by
    by_contra! full
    have sub : univ ⊆ A ∪ B := fun i _ => full i
    exact (by decide : ¬ (univ : Finset (Fin 3)).card ≤ 2) ((card_le_card sub).trans t)
  refine ⟨shift i,fun e => out (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)),
    fun e => out (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)),?_⟩
  intro b
  apply Finite.injective_iff_bijective.mp
  intro j k h
  cases b <;> simpa [shift] using h

end ThreeEdges.Arrows
