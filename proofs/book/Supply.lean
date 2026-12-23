import Flow

/-! # Choosing the initial family of full states

Remember only the private vertices on their release side. An exchange
of a vacancy preserves this record. Two fillings of the same record
can therefore be compared without following a path of partitions.
-/

namespace ThreeEdges.Support.Rows
open Finset
variable {V I L : Type} [DecidableEq V] [DecidableEq I] [DecidableEq L]
    {A : Rows V I L} {s t : Sides V} {i j : L} {x y : V}

/-- A possible filling, described entirely by full states. -/
def ExitAt (A : Rows V I L) (allowed : Sides V → Prop)
    (s : Sides V) (x : V) (j : L) :=
  ∃ t y, allowed t ∧ y ∈ A.outside t j ∧
    ∀ k, (A.outside t k).erase y = (A.outside s k).erase x

/-- Every closed label has at least as many shared occupants as
shared members away. At an open label we can instead fill there. -/
def Component (A : Rows V I L) (allowed : Sides V → Prop)
    (s : Sides V) (i : L) (x : V) :=
  ∃ E : Arrows V L, A.OpenRow s E i ∧ ∀ j,
    (E.enter j).card ≤ (E.leave j).card ∨
    A.OpenRow s E j ∧ A.ExitAt allowed s x j

omit [DecidableEq L] [DecidableEq V] in
theorem own (hx : x ∈ A.outside s i) (hy : x ∈ A.pool j (t (A.side j))) : i = j :=
  A.separate (mem_filter.mp hx).2 (mem_filter.mp hy).2

omit [DecidableEq L] in
theorem unchanged (hx : x ∈ A.outside s i) {k : L} (ne : k ≠ i) :
    (A.outside s k).erase x = A.outside s k :=
  erase_eq_of_notMem (fun h => ne (own h hx))

variable [Fintype V] [Fintype L]

/-- Comparing two fillings changes just two terms of the sum. -/
private theorem improves {E : Arrows V L} (hx : x ∈ A.outside s i)
    (bad : 0 < A.debt s i) (hy : y ∈ A.outside t j)
    (eq : ∀ k, (A.outside t k).erase y = (A.outside s k).erase x)
    (ne : j ≠ i) (free : A.OpenRow s E j)
    (full : ∀ b, Disjoint (s b) (s (!b)) ∧ ∀ v, v ∈ s b ∨ v ∈ s (!b))
    (spare : (E.leave j).card < (E.enter j).card) : A.score t < A.score s := by
  have drop : A.debt t i < A.debt s i := by
    have e := eq i
    rw [unchanged hy ne.symm] at e
    have less := congrArg card e
    rw [card_erase_of_mem hx] at less
    have pos := card_pos.mpr (show (A.outside s i).Nonempty from ⟨_,hx⟩)
    unfold debt at bad ⊢
    omega
  have zero : A.debt t j = 0 := by
    have e := eq j
    rw [unchanged hx ne] at e
    have more := congrArg card e
    rw [card_erase_of_mem hy] at more
    have fit := free.bound (full _).1
    unfold debt
    rw [A.total s j full]
    omega
  apply sum_lt_sum _ ⟨i,mem_univ _,drop⟩
  intro k _
  by_cases a : k = i
  · exact a.symm ▸ drop.le
  by_cases b : k = j
  · subst k
    rw [zero]
    exact Nat.zero_le _
  have h := eq k
  rw [unchanged hx a,unchanged hy b] at h
  simp [debt,h]

/-- A shortage at the initial release forces a net exporter of arrows.
At a net importer a filling leaves zero debt, contradicting minimality. -/
theorem supply {allowed : Sides V → Prop}
    (full : ∀ b, Disjoint (s b) (s (!b)) ∧ ∀ v, v ∈ s b ∨ v ∈ s (!b))
    (best : ∀ t, allowed t → A.score s ≤ A.score t)
    (hx : x ∈ A.outside s i) (c : A.Component allowed s i x) :
    (A.outside s i).card + 7 ≤ (A.carrier i).card + (A.inside s i).card := by
  by_contra! small
  obtain ⟨E,start,rows⟩ := c
  have bad : 0 < A.debt s i := by
    unfold debt
    rw [A.total s i full]
    omega
  have more : (E.enter i).card < (E.leave i).card := by
    have := start.bound (full _).1
    omega
  obtain ⟨j,spare⟩ := E.sink more
  have ne : j ≠ i := fun e => (e ▸ spare : (E.leave i).card < (E.enter i).card).not_ge more.le
  obtain ⟨free,t,y,ok,hy,eq⟩ := (rows j).resolve_left spare.not_ge
  exact (improves hx bad hy eq ne free full spare).not_ge (best t ok)

#print axioms supply
end ThreeEdges.Support.Rows
