import PaletteCut
import Mathlib.Combinatorics.Hall.Basic

/-! # Prescribing one colour when the cut has many edges -/
namespace ThreeEdges.Palette
open Finset BK9.V3

/-- The information on a cut that survives a permutation of colours. -/
def types {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (c d : V → ℕ) :=
  (cutEdges G A B).image (fun e => (c e.1,d e.2))

/-- No forbidden rectangle large enough to block a prescribed match.
At four colours the minimal forbidden shapes are 1 by 3, 2 by 2 and 3 by 1. -/
def Room (k : ℕ) (E : Finset (ℕ × ℕ)) :=
  ∀ I J : Finset ℕ, I.Nonempty → J.Nonempty → I ×ˢ J ⊆ E → I.card + J.card < k

variable {k a b : ℕ} {E F : Finset (ℕ × ℕ)}

theorem Room.mono (h : Room k E) (sub : F ⊆ E) : Room k F :=
  fun I J i j s => h I J i j (s.trans sub)

theorem room_of_few (few : E.card ≤ 2) : Room 4 E := by
  intro I J i j s
  have h := (card_le_card s).trans few
  rw [card_product] at h
  have := card_pos.mpr i
  have := card_pos.mpr j
  nlinarith

/-- Delete the prescribed row and column. A Hall shortage in the
remaining square would give the excluded rectangle. -/
theorem Room.matching (room : Room k E) (hb : b < k) (ha : a < k) (free : (b,a) ∉ E) :
    ∃ f : ℕ → ℕ, f b = a ∧ Set.InjOn f ↑(range k) ∧
      ∀ i < k, f i < k ∧ (i,f i) ∉ E := by
  classical
  let R := (range k).erase b
  let C := (range k).erase a
  let L (i : R) := C.filter fun j => (i.val,j) ∉ E
  have same : R.card = k-1 := by simp [R,card_erase_of_mem,mem_range,hb]
  have size : C.card = k-1 := by simp [C,card_erase_of_mem,mem_range,ha]
  have hall (S : Finset R) : S.card ≤ (S.biUnion L).card := by
    by_contra! lt
    let I := S.image Subtype.val
    let J := C \ S.biUnion L
    have i : I.card = S.card := card_image_of_injective _ Subtype.val_injective
    have le : S.card ≤ R.card := by simpa only [Fintype.card_coe] using card_le_univ S
    have j : C.card - (S.biUnion L).card ≤ J.card := le_card_sdiff ..
    have cut : I ×ˢ J ⊆ E := by
      rintro ⟨u,v⟩ h
      obtain ⟨inI,inJ⟩ := mem_product.mp h
      obtain ⟨w,ws,rfl⟩ := mem_image.mp inI
      obtain ⟨vc,no⟩ := mem_sdiff.mp inJ
      exact by_contra fun e => no (mem_biUnion.mpr ⟨w,ws,mem_filter.mpr ⟨vc,e⟩⟩)
    have := room I J (card_pos.mp (by omega)) (card_pos.mp (by omega)) cut
    omega
  obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp hall
  let f (i : ℕ) := if h : i ∈ R then g ⟨i,h⟩ else a
  have pin : f b = a := by simp [f,R]
  have other {i} (r : i ∈ R) : f i ≠ a ∧ f i < k ∧ (i,f i) ∉ E := by
    have t := mem_filter.mp (ok ⟨i,r⟩)
    obtain ⟨ne,h⟩ := mem_erase.mp t.1
    simp only [f,dite_eq_left r]
    exact ⟨ne,mem_range.mp h,t.2⟩
  refine ⟨f,pin,?_,?_⟩
  · intro i hi j hj eq
    by_cases u : i = b
    · subst i
      exact by_contra fun n => (other (mem_erase.mpr ⟨Ne.symm n,hj⟩)).1 (eq.symm.trans pin)
    have r : i ∈ R := mem_erase.mpr ⟨u,hi⟩
    have ne : j ≠ b := fun e => (other r).1 (eq.trans (e.symm ▸ pin))
    have t : j ∈ R := mem_erase.mpr ⟨ne,hj⟩
    simp only [f,dite_eq_left r,dite_eq_left t] at eq
    exact congrArg Subtype.val (inj eq)
  intro i hi
  by_cases e : i = b
  · subst i
    rw [pin]
    exact ⟨ha,free⟩
  exact (other (mem_erase.mpr ⟨e,mem_range.mpr hi⟩)).2

#print axioms Room.matching
end ThreeEdges.Palette
