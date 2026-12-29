import SharedRows

/-! # A limitation of separate reservations

If each selected row lies in one of n sets of size at most 2k+1,
the maximum deficit is at least the number of rows minus kn.
The sets may overlap and the choices of rows are arbitrary.
-/
namespace ThreeEdges.Borrow
open Finset
variable {T V I : Type} [DecidableEq V]

theorem columns (R : T → Finset V) (C : I → Finset V)
    (k : ℕ) (small : ∀ i, (C i).card ≤ 2*k+1)
    (K : Finset I) (D : Finset T)
    (row : ∀ t ∈ D, ∃ i ∈ K, R t ⊆ C i) :
    ∃ A ⊆ D, (A.biUnion R).card + D.card ≤ 2 * A.card + k * K.card := by
  classical
  induction K using Finset.induction_on generalizing D with
  | empty =>
    have h : D = ∅ := eq_empty_of_forall_notMem fun t a => by simpa using row t a
    exact ⟨∅,empty_subset _,by simp [h]⟩
  | @insert i K h ih =>
    let B := D.filter fun t => R t ⊆ C i
    have sub : B ⊆ D := filter_subset ..
    have rest (t) (a : t ∈ D \ B) : ∃ j ∈ K, R t ⊆ C j := by
      obtain ⟨u,n⟩ := mem_sdiff.mp a
      obtain ⟨j,m,s⟩ := row t u
      exact ⟨j,(mem_insert.mp m).resolve_left (fun e => n (mem_filter.mpr ⟨u,e ▸ s⟩)),s⟩
    obtain ⟨A,a,b⟩ := ih (D \ B) rest
    have eq := card_sdiff_add_card_eq_card sub
    rw [card_insert_of_notMem h,Nat.mul_succ]
    by_cases l : B.card ≤ k
    · exact ⟨A,a.trans sdiff_subset,by omega⟩
    have dis : Disjoint A B := disjoint_left.mpr fun _ k => (mem_sdiff.mp (a k)).2
    have inc : (A ∪ B).biUnion R ⊆ A.biUnion R ∪ C i := by
      intro x m
      obtain ⟨t,v,w⟩ := mem_biUnion.mp m
      rcases mem_union.mp v with r|r
      · exact mem_union_left _ (mem_biUnion.mpr ⟨t,r,w⟩)
      exact mem_union_right _ ((mem_filter.mp r).2 w)
    refine ⟨A ∪ B,union_subset (a.trans sdiff_subset) sub,?_⟩
    have g := (card_le_card inc).trans (card_union_le _ _)
    rw [card_union_of_disjoint dis]
    have := small i
    omega

end ThreeEdges.Borrow
