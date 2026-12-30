import BoundaryForest

/-! # A triple suffices when one of its switches has at most two uses -/
namespace ThreeEdges.Boundary
open Finset ThreeEdges.Forest
open scoped Classical
variable {V T : Type} [DecidableEq V]
  {S : Finset T} {A : T → Finset V} {R : T → V → V → Prop}

def charge (U C : Finset V) :=
  (U ∩ C).card / 2 + if (U ∩ C).card = 3 ∧ U.card = 3 then 1 else 0

theorem pay_triples (cap : ∀ x, (S.filter fun t => x ∈ A t).card ≤ 3)
    (pair : ∀ x y, x ≠ y → (S.filter fun t => x ∈ A t ∧ y ∈ A t).card ≤ 2)
    (light : ∀ t ∈ S, (A t).card = 3 → ∃ x ∈ A t, (S.filter fun u => x ∈ A u).card ≤ 2)
    (C : Finset V) (pos : C.Nonempty) :
    (∑ t ∈ S, charge (A t) C) + 2 ≤ 2 * C.card := by
  classical
  let B := S.filter fun t => (A t ∩ C).card = 3 ∧ (A t).card = 3
  have sum : (∑ t ∈ S, charge (A t) C) =
      (∑ t ∈ S, (A t ∩ C).card / 2) + B.card := by
    simp only [charge,sum_add_distrib,B,card_filter]
  rw [sum]
  rcases B.eq_empty_or_nonempty with z|ne
  · simpa [z] using price cap pair C pos
  let L := C.filter fun x => (S.filter fun t => x ∈ A t).card ≤ 2
  have sub (t) (h : t ∈ B) : A t ⊆ C := by
    obtain ⟨_,u,v⟩ := mem_filter.mp h
    exact (eq_of_subset_of_card_le (inter_subset_left (s₁ := A t) (s₂ := C))
      (v.trans u.symm).le) ▸ (show A t ∩ C ⊆ C from inter_subset_right)
  have small : B.card ≤ 2 * L.card := by
    have inc : B ⊆ L.biUnion (fun x => S.filter fun t => x ∈ A t) := by
      intro t h
      obtain ⟨i,_,e⟩ := mem_filter.mp h
      obtain ⟨x,a,k⟩ := light _ i e
      exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨sub _ h a,k⟩,mem_filter.mpr ⟨i,a⟩⟩
    refine ((card_le_card inc).trans card_biUnion_le).trans ?_
    simpa [mul_comm] using sum_le_sum (s := L) (fun x i =>
      show (S.filter fun t => x ∈ A t).card ≤ 2 from (mem_filter.mp i).2)
  let mass := ∑ t ∈ S, (A t ∩ C).card
  have budget : mass + L.card ≤ 3 * C.card := by
    have h := sum_le_sum (s := C) (fun x _ =>
      show (S.filter fun t => x ∈ A t).card + (if (S.filter fun t => x ∈ A t).card ≤ 2
        then 1 else 0) ≤ 3 by have := cap x; split <;> omega)
    rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,mul_comm C.card] at h
    have e : mass = ∑ x ∈ C, (S.filter fun t => x ∈ A t).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => by rw [← card_filter,filter_mem_eq_inter,inter_comm]
    rw [e]; exact h
  have k : 2 * (∑ t ∈ S, (A t ∩ C).card / 2) + B.card ≤ mass := by
    unfold mass B
    rw [card_filter,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun t _ => by split <;> omega
  have lo : 3 * B.card ≤ mass := by
    unfold mass B
    rw [card_filter,mul_sum]
    exact sum_le_sum fun t _ => by split <;> omega
  have ge : 3 ≤ C.card := by
    obtain ⟨t,h⟩ := ne
    exact (mem_filter.mp h).2.2.ge.trans (card_le_card (sub t h))
  have := card_pos.mpr ne
  by_contra! no
  have e : C.card = 3 ∧ B.card = 2 := by omega
  have all (t) (h : t ∈ B) : A t = C :=
    eq_of_subset_of_card_le (sub t h) (e.1.trans (mem_filter.mp h).2.2.symm).le
  have le (t) (h : t ∈ S) : (A t ∩ C).card / 2 ≤ if t ∈ B then 1 else 0 := by
    have sz := card_le_card (inter_subset_right (s₁ := A t) (s₂ := C))
    split
    · omega
    next out =>
      by_contra! big
      obtain ⟨x,m,y,j,n⟩ := one_lt_card.mp (show 1 < (A t ∩ C).card by omega)
      have inc : insert t B ⊆ S.filter fun u => x ∈ A u ∧ y ∈ A u := by
        apply insert_subset (mem_filter.mpr ⟨h,(mem_inter.mp m).1,(mem_inter.mp j).1⟩)
        intro u a
        exact mem_filter.mpr ⟨(mem_filter.mp a).1,by rw [all u a]; exact ⟨(mem_inter.mp m).2,(mem_inter.mp j).2⟩⟩
      have v := (card_le_card inc).trans (pair _ _ n)
      rw [card_insert_of_notMem out] at v
      omega
  have g := sum_le_sum le
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (show B ⊆ S from filter_subset ..)] at g
  omega

theorem fits_three [Fintype V] (large : ∀ t ∈ S, 3 ≤ (A t).card)
    (cap : ∀ x, (S.filter fun t => x ∈ A t).card ≤ 3)
    (pair : ∀ x y, x ≠ y → (S.filter fun t => x ∈ A t ∧ y ∈ A t).card ≤ 2)
    (light : ∀ t ∈ S, (A t).card = 3 → ∃ x ∈ A t, (S.filter fun u => x ∈ A u).card ≤ 2)
    (offer : ∀ t ∈ S, ∀ x ∈ A t, ∃ y ∈ A t, y ≠ x ∧ R t x y) :
    Fits S R := by
  intro p
  let B := S.filter (Closed R p)
  let I := univ.image p
  let C := fun i => univ.filter fun x => p x = i
  have member {i x} : x ∈ C i ↔ p x = i := by simp [C]
  have inc : B ⊆ S := filter_subset ..
  have low (t) (a : t ∈ B) : 2 ≤ ∑ i ∈ I, charge (A t) (C i) := by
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
    have pay (i) (_ : i ∈ I) : (A t ∩ C i).card ≤ (if (A t).card = 3 then 2 else 3) * charge (A t) (C i) := by
      have ne : (A t ∩ C i).card ≠ 1 := by
        intro e
        obtain ⟨x,h⟩ := card_eq_one.mp e
        have ⟨u,v⟩ := mem_inter.mp (show x ∈ A t ∩ C i by simp [h])
        obtain ⟨y,w,n,g⟩ := offer t (inc a) x u
        have j := mem_inter.mpr ⟨w,member.mpr (((mem_filter.mp a).2 x y g).symm.trans
          (member.mp v))⟩
        exact n (mem_singleton.mp (h ▸ j : y ∈ ({x} : Finset V)))
      have := card_le_card (inter_subset_left (s₁ := A t) (s₂ := C i))
      unfold charge
      split_ifs <;> omega
    have k := sum_le_sum pay
    rw [total,← mul_sum] at k
    have := large t (inc a)
    split at k <;> omega
  have high (i) (a : i ∈ I) :
      (∑ t ∈ B, charge (A t) (C i)) + 2 ≤ 2 * (C i).card := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    refine pay_triples (A := A) (fun v => (card_le_card (filter_subset_filter _ inc)).trans (cap v))
      (fun v w n => (card_le_card (filter_subset_filter _ inc)).trans (pair _ _ n))
      ?_ _ ⟨x,member.mpr rfl⟩
    intro t m k
    obtain ⟨y,h,l⟩ := light t (inc m) k
    exact ⟨y,h,(card_le_card (filter_subset_filter _ inc)).trans l⟩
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
