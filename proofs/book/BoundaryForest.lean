import BitForest

/-! # When parity tests can all be broken

Each test involves at least four switches. At every one of its switches
a comparison with another switch of the same test suffices. Three tests
per switch are allowed unless the same pair recurs in all three. -/
namespace ThreeEdges.Boundary
open Finset ThreeEdges.Forest
open scoped Classical
variable {V T : Type} [Fintype V] [DecidableEq V]
  {S : Finset T} {A : T → Finset V} {R : T → V → V → Prop}

omit [Fintype V] in
/-- Charge half the number of switches inside a part, rounding down
separately for every test. A triple then costs just one. -/
theorem price (cap : ∀ x, (S.filter fun t => x ∈ A t).card ≤ 3)
    (pair : ∀ x y, x ≠ y → (S.filter fun t => x ∈ A t ∧ y ∈ A t).card ≤ 2)
    (C : Finset V) (pos : C.Nonempty) :
    (∑ t ∈ S, (A t ∩ C).card / 2) + 2 ≤ 2 * C.card := by
  by_cases small : C.card < 2
  · have z : (∑ t ∈ S, (A t ∩ C).card / 2) = 0 := by
      apply sum_eq_zero
      intro t _
      have := card_le_card (inter_subset_right (s₁ := A t) (s₂ := C))
      omega
    have := card_pos.mpr pos
    omega
  by_cases two : C.card = 2
  · obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp two
    have h := pair x y n
    rw [card_filter] at h
    have le : (∑ t ∈ S, (A t ∩ {x,y}).card / 2) ≤
        ∑ t ∈ S, if x ∈ A t ∧ y ∈ A t then 1 else 0 := by
      apply sum_le_sum
      intro t _
      have sub : A t ∩ {x,y} ⊆ ({x,y} : Finset V) := inter_subset_right
      have sz := card_le_card sub
      split
      · omega
      next no =>
        have : (A t ∩ {x,y}).card < 2 := by
          by_contra! ge
          have e := eq_of_subset_of_card_le sub (two.le.trans ge)
          exact no ⟨(mem_inter.mp (e.symm ▸ mem_insert_self x {y} :
            x ∈ A t ∩ {x,y})).1,(mem_inter.mp (show y ∈ A t ∩ {x,y} by rw [e]; simp)).1⟩
        omega
    omega
  have mass : (∑ t ∈ S, (A t ∩ C).card) ≤ 3 * C.card := by
    have h := sum_le_sum (s := C) (fun x _ => cap x)
    simp_rw [card_filter] at h
    rw [sum_comm,sum_const,smul_eq_mul,mul_comm C.card] at h
    exact le_trans (le_of_eq (sum_congr rfl fun t _ => by
      rw [← card_filter,filter_mem_eq_inter,inter_comm])) h
  have h := sum_le_sum (s := S) (fun t _ => show 2 * ((A t ∩ C).card / 2) ≤
    (A t ∩ C).card by omega)
  rw [← mul_sum] at h
  omega

theorem fits (large : ∀ t ∈ S, 4 ≤ (A t).card)
    (cap : ∀ x, (S.filter fun t => x ∈ A t).card ≤ 3)
    (pair : ∀ x y, x ≠ y → (S.filter fun t => x ∈ A t ∧ y ∈ A t).card ≤ 2)
    (offer : ∀ t ∈ S, ∀ x ∈ A t, ∃ y ∈ A t, y ≠ x ∧ R t x y) :
    Fits S R := by
  intro p
  let B := S.filter (Closed R p)
  let I := univ.image p
  let C := fun i => univ.filter fun x => p x = i
  have member {i x} : x ∈ C i ↔ p x = i := by simp [C]
  have inc : B ⊆ S := filter_subset ..
  have low (t) (a : t ∈ B) : 2 ≤ ∑ i ∈ I, (A t ∩ C i).card / 2 := by
    have total : ∑ i ∈ I, (A t ∩ C i).card = (A t).card := by
      have h := sum_fiberwise_of_maps_to
        (show ∀ x ∈ A t, p x ∈ I from fun x _ => mem_image_of_mem p (mem_univ x))
        (fun _ => (1 : ℕ))
      simpa only [sum_const,smul_eq_mul,mul_one] using
        (show ∑ i ∈ I, ∑ _x ∈ A t ∩ C i, (1 : ℕ) = ∑ _x ∈ A t, (1 : ℕ) by
          convert h using 2
          rename_i i _
          congr 1
          ext x
          simp [C])
    have pay (i) (_ : i ∈ I) : (A t ∩ C i).card ≤ 3 * ((A t ∩ C i).card / 2) := by
      have ne : (A t ∩ C i).card ≠ 1 := by
        intro e
        obtain ⟨x,h⟩ := card_eq_one.mp e
        have ⟨u,v⟩ := mem_inter.mp (show x ∈ A t ∩ C i by simp [h])
        obtain ⟨y,w,n,g⟩ := offer t (inc a) x u
        have j := mem_inter.mpr ⟨w,member.mpr (((mem_filter.mp a).2 x y g).symm.trans
          (member.mp v))⟩
        exact n (mem_singleton.mp (h ▸ j : y ∈ ({x} : Finset V)))
      omega
    have k := sum_le_sum pay
    rw [total,← mul_sum] at k
    have := large t (inc a)
    omega
  have high (i) (a : i ∈ I) :
      (∑ t ∈ B, (A t ∩ C i).card / 2) + 2 ≤ 2 * (C i).card := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    exact price (A := A) (fun v => (card_le_card (filter_subset_filter _ inc)).trans (cap v))
      (fun v w n => (card_le_card (filter_subset_filter _ inc)).trans (pair _ _ n))
      _ ⟨x,member.mpr rfl⟩
  have a := sum_le_sum low
  have h := sum_le_sum high
  have size : ∑ i ∈ I, (C i).card = Fintype.card V := by
    simpa [C] using sum_fiberwise_of_maps_to
      (show ∀ x ∈ (univ : Finset V), p x ∈ I from fun x _ => mem_image_of_mem p (mem_univ x))
      (fun _ => (1 : ℕ))
  rw [sum_const,smul_eq_mul,sum_comm] at a
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,size] at h
  change B.card ≤ Fintype.card V - I.card
  omega

end ThreeEdges.Boundary
