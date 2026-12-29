import LocalShifts

/-! # If exactly four requests forbid all translations
Two equal local sums force every local sum to agree, provided we
can also rotate. In particular two whole triples and a singleton
cannot occur on a high triangle.
-/
namespace ThreeEdges.Rotate
open Finset
open scoped Classical

variable {V I T J : Type} [DecidableEq I] [DecidableEq V]
    {H : Finset V} {b : V → I} {U : T → Finset V} {R : J → Finset V}
    [Fintype T] {A : Finset J} {i : I} {c : V → Ink}

theorem collide : ∀ x y u v : Ink, x ≠ y → u ≠ v →
    ∃ r : Fin 3, spin r x + u = spin r y + v := by decide

omit [DecidableEq I] in
theorem spin_sum (B : Finset V) (c : V → Ink) (r : Fin 3) :
    ∑ x ∈ B, spin r (c x) = spin r (∑ x ∈ B, c x) := by
  have zero : ∀ s : Fin 3, spin s 0 = 0 := by decide
  have add : ∀ (s : Fin 3) (x y : Ink), spin s (x+y) = spin s x + spin s y := by decide
  induction B using Finset.induction_on with
  | empty => simp [zero]
  | insert x B h ih => rw [sum_insert h,sum_insert h,add,ih]

theorem split_turn (B : Finset V) (r : Fin 3) :
    (∑ x ∈ B, turn b i r c x) = spin r (∑ x ∈ slice b B i, c x) +
      ∑ x ∈ B.filter (fun x => b x ≠ i), c x := by
  rw [← sum_filter_add_sum_filter_not B (fun x => b x = i),← spin_sum]
  exact congrArg₂ (· + ·)
    (sum_congr rfl (fun x hx => ite_eq_left (mem_filter.mp hx).2))
    (sum_congr rfl (fun x hx => ite_eq_right (mem_filter.mp hx).2))

theorem rigid (sub : ∀ t, U t ⊆ H)
    (pairs : ∀ t i, touches b U i t → (slice b (U t) i).card = 2)
    (bad : Blocked H b U R A) (ok : GoodOff H b U R A i c)
    (free : loadAt b U i = 0) (four : (hits b R A i).card = 4)
    (only : ∀ j ∈ A, j ∉ hits b R A i → (slice b (R j) i).card = 0)
    (a d e : J) (ha : a ∈ hits b R A i) (hd : d ∈ hits b R A i)
    (he : e ∈ hits b R A i) (ne : d ≠ e)
    (same : ∑ x ∈ slice b (R d) i, c x = ∑ x ∈ slice b (R e) i, c x) :
    ∑ x ∈ slice b (R a) i, c x = ∑ x ∈ slice b (R d) i, c x := by
  let localSum (j) := ∑ x ∈ slice b (R j) i, c x
  let out (j) := ∑ x ∈ (R j).filter (fun x => b x ≠ i), c x
  have inj (r : Fin 3) : Set.InjOn (fun j => spin r (localSum j) + out j)
      ↑(hits b R A i) := by
    have good : GoodOff H b U R A i (turn b i r c) := by
      refine ⟨free_turn ok.1 free r,fun j m n => ?_⟩
      have keep (x) (h : x ∈ R j) : turn b i r c x = c x := by
        apply ite_eq_right
        intro w
        have mem : x ∈ slice b (R j) i := mem_filter.mpr ⟨h,w⟩
        exact (card_pos.mpr ⟨_,mem⟩).ne' (only _ m n)
      rw [sum_congr rfl keep]
      exact ok.2 _ m n
    intro j u k v eq
    apply (pressure sub pairs bad good (by omega)).2.2 (by omega) four u v
    simp only [split_turn]
    exact eq
  have unique (j) (m : j ∈ hits b R A i) (h : localSum a ≠ localSum j) :
      out a = out j := by
    by_contra no
    obtain ⟨r,eq⟩ := collide _ _ _ _ h no
    exact h (congrArg localSum (inj r ha m eq))
  change localSum d = localSum e at same
  change localSum a = localSum d
  by_contra h
  have t := (unique _ hd h).symm.trans (unique _ he (by rwa [← same]))
  exact ne (inj 0 hd he (congrArg₂ (· + ·) (congrArg (spin 0) same) t))

theorem one_three (proper : Proper H b c)
    {B : Finset V} (inc : B ⊆ slice b H i)
    (one : B.card = 1) (three : (slice b H i).card = 3) :
    (∑ x ∈ B, c x) ≠ ∑ x ∈ slice b H i, c x := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp one
  have hx := singleton_subset_iff.mp inc
  obtain ⟨y,z,n,e⟩ := card_eq_two.mp (show ((slice b H i).erase x).card = 2 by
    rw [card_erase_of_mem hx,three])
  have hy := mem_filter.mp (mem_of_mem_erase (show y ∈ (slice b H i).erase x by rw [e]; simp))
  have hz := mem_filter.mp (mem_of_mem_erase (show z ∈ (slice b H i).erase x by rw [e]; simp))
  rw [sum_singleton,← add_sum_erase _ c hx,e,sum_pair n]
  intro h
  have z0 := add_left_cancel ((add_zero (c x)).trans h)
  exact proper y hy.1 z hz.1 (hy.2.trans hz.2.symm) n
    (add_right_cancel (z0.symm.trans (twice _).symm))

end ThreeEdges.Rotate
