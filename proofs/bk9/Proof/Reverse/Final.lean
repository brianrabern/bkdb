import Branch.Five

/-! # B reverse-006

A BK9 counterexample of *globally* minimum order contains a seven-clique.
The size comparison runs over all BK9 counterexamples, with no restriction
on the number of edges or any additional clique restrictions.
-/

namespace BK9.Reverse

/-- The five-colour premise of the density argument, proved by induction. -/
theorem nested : Nested := Branch.nested_of_five Branch.five

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- B reverse-006. Every minimum-order BK9 counterexample contains a K₇. -/
theorem minimum_seven (g : Minimum G) : ∃ Q, G.IsNClique 7 Q := by
  classical
  exact minimum_seven_of_nested nested g

theorem reduction : Reduction := fun _ _ _ _ _ g => minimum_seven g

/-- Expanded version with only graph-theoretic hypotheses. -/
theorem seven_of_minimum_order
    (degree : ∀ v, G.degree v ≤ 9) (free : G.CliqueFree 9) (bad : ¬ G.Colorable 8)
    (smaller : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W < Fintype.card V →
      (∀ w, H.degree w ≤ 9) → H.CliqueFree 9 → H.Colorable 8) :
    ∃ Q, G.IsNClique 7 Q := by
  refine minimum_seven ⟨⟨degree,free,bad⟩,?_⟩
  intro W _ _ H _ h
  exact le_of_not_gt (fun lt =>
    h.not_colorable (smaller W H lt h.degree_le h.cliqueFree))

/-- If BK9 fails there is a minimum counterexample containing a seven-clique. -/
theorem obstruction (h : ¬ Statement) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      Minimum H ∧ ∃ Q, H.IsNClique 7 Q := by
  obtain ⟨W,i,_,H,d,m⟩ := exists_mule h
  exact ⟨W,i,H,d,minimum_of_mule m,minimum_seven (minimum_of_mule m)⟩

/-- The remaining cases for a global minimum are clique numbers seven and eight. -/
theorem remaining : Statement ↔ Excludes 7 ∧ Excludes 8 := by
  constructor
  · intro h
    have no (k : ℕ) : Excludes k := by
      intro W _ _ H _ m
      exact False.elim (m.not_colorable (h W H m.degree_le m.cliqueFree))
    exact ⟨no 7,no 8⟩
  · exact fun ⟨a,b⟩ => finish reduction a b

end BK9.Reverse
