import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! Exchanges at a minimum number of 2+2 rows. k counts entries in a
specified half. Moving a port out with row set P and another in with
row set Q subtracts the P-indicator and adds the Q-indicator. -/
namespace Spare.Exchange
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]

def balanced (k : L → ℤ) := univ.filter fun x => k x = 2

def turn (k : L → ℤ) (P Q : Finset L) (x : L) : ℤ :=
  k x - (if x ∈ P then 1 else 0) + (if x ∈ Q then 1 else 0)

structure Move (k : L → ℤ) (P Q : Finset L) : Prop where
  two : P.card = 2
  full : P ⊆ balanced k
  cap : Q.card ≤ 2
  sep : Disjoint P Q
  opt : (balanced k).card ≤ (balanced (turn k P Q)).card

variable {k : L → ℤ} {P Q T U : Finset L}

/-- Either opposite port sees exactly two rows, both with just one
entry in the specified half. A single move stays at the minimum. -/
theorem single (h : Move k P Q) :
    Q.card = 2 ∧ (∀ x ∈ Q, k x = 1) ∧
    balanced (turn k P Q) = (balanced k \ P) ∪ Q := by
  have sub : balanced (turn k P Q) ⊆ (balanced k \ P) ∪ Q := by
    intro x hx
    have e := (mem_filter.mp hx).2
    by_cases q : x ∈ Q
    · exact mem_union_right _ q
    by_cases p : x ∈ P
    · simp [turn,p,q,(mem_filter.mp (h.full p)).2] at e
    simp [turn,p,q] at e
    simp [balanced,e,p]
  have lo := h.opt
  have le := (card_le_card sub).trans (card_union_le _ _)
  have ct := card_sdiff_add_card_eq_card h.full
  have two := h.two
  have cap := h.cap
  have eq := eq_of_subset_of_card_le sub ((card_union_le _ _).trans (by omega))
  refine ⟨by omega,?_,eq⟩
  intro x q
  have p : x ∉ P := disjoint_left.mp h.sep.symm q
  have m : x ∈ balanced (turn k P Q) := eq.symm ▸ mem_union_right _ q
  have e := (mem_filter.mp m).2
  simp only [turn,ite_eq_left q,ite_eq_right p] at e
  omega

/-- Two moves at distinct cliques taking ports out of the same half.
A shared new row forces *both* old rows to coincide. -/
theorem overlap (h : Move k P Q) (g : Move k T U)
    (opt : (balanced k).card ≤ (balanced (turn (turn k P Q) T U)).card)
    {x : L} (qx : x ∈ Q) (ux : x ∈ U) : P = T := by
  have sub : balanced (turn (turn k P Q) T U) ⊆
      (balanced k \ (P ∪ T)) ∪ ((Q.erase x) ∪ (U.erase x)) := by
    intro y hy
    have e := (mem_filter.mp hy).2
    by_cases same : y = x
    · subst y
      have np := disjoint_left.mp h.sep.symm qx
      have nt := disjoint_left.mp g.sep.symm ux
      simp [turn,np,nt,qx,ux,(single h).2.1 x qx] at e
    by_cases q : y ∈ Q
    · exact mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨same,q⟩))
    by_cases u : y ∈ U
    · exact mem_union_right _ (mem_union_right _ (mem_erase.mpr ⟨same,u⟩))
    simp only [turn,ite_eq_right q,ite_eq_right u] at e
    have np : y ∉ P := by
      intro p
      have := (mem_filter.mp (h.full p)).2
      split_ifs at e <;> omega
    have nt : y ∉ T := by
      intro t
      have := (mem_filter.mp (g.full t)).2
      simp [np,t] at e
      omega
    simp [np,nt] at e
    simp [balanced,e,np,nt]
  have le := (card_le_card sub).trans (card_union_le _ _)
  have l := card_union_le (Q.erase x) (U.erase x)
  have a := card_erase_add_one qx
  have b := card_erase_add_one ux
  have c := card_sdiff_add_card_eq_card (union_subset h.full g.full)
  have p := h.two
  have t := g.two
  have q := h.cap
  have u := g.cap
  have eq := eq_of_subset_of_card_le (show P ⊆ P ∪ T from subset_union_left) (by omega)
  exact (eq_of_subset_of_card_le (show T ⊆ P from eq.symm ▸ subset_union_right) (by omega)).symm

/-- A clique with both ports doubled has private opposite contacts
relative to every other clique with a doubled port on this side. -/
theorem privateRows {P' : Finset L} (h : Move k P Q) (h' : Move k P' Q)
    (diff : P ≠ P') (g : Move k T U)
    (opt : (balanced k).card ≤ (balanced (turn (turn k P Q) T U)).card)
    (opt' : (balanced k).card ≤ (balanced (turn (turn k P' Q) T U)).card) :
    Disjoint Q U :=
  disjoint_left.mpr fun _ m n => diff
    ((overlap h g opt m n).trans (overlap h' g opt' m n).symm)

/-- In a smallest overloaded set, two degree-three vertices cannot
share both old rows unless they are the entire set. Removing them
loses at most four edges, leaving a smaller overload. -/
theorem boundaryPair {n edges remaining common : ℕ} (large : 3 ≤ n)
    (over : 2*n ≤ edges+1) (minimal : remaining+2 ≤ 2*(n-2))
    (remove : edges+common ≤ remaining+6) : common ≤ 1 := by omega

/-- Count all private rows and all internal rows together. -/
theorem total {S : Type*} (A : Finset S) (four : S → Finset L)
    (B : Finset L) (over : 2*A.card ≤ B.card+1)
    (size : ∀ v ∈ A, (four v).card = 4)
    (priv : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → Disjoint (four v) (four w))
    (away : ∀ v ∈ A, Disjoint B (four v)) :
    6*A.card ≤ Fintype.card L + 1 := by
  classical
  have dis : Disjoint B (A.biUnion four) := by
    apply disjoint_left.mpr
    intro x bx m
    obtain ⟨v,h,hx⟩ := mem_biUnion.mp m
    exact disjoint_left.mp (away v h) bx hx
  have ct := card_le_univ (B ∪ A.biUnion four)
  rw [card_union_of_disjoint dis,card_biUnion (fun v hv w hw ne => priv v hv w hw ne),
    sum_congr rfl size,sum_const] at ct
  change B.card + A.card * 4 ≤ Fintype.card L at ct
  omega

#print axioms boundaryPair
#print axioms total
#print axioms single
#print axioms overlap
#print axioms privateRows
end Spare.Exchange
