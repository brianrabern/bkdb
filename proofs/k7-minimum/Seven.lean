import Seven.Return

/-! # A seven-clique at minimum order

A BK9 counterexample of *globally* minimum order contains a seven-clique.
The size comparison runs over all BK9 counterexamples, with no restriction
on the number of edges or any additional clique restrictions.
-/

namespace BK9.Reverse

/-- The five-colour premise of the density argument, proved by induction. -/
theorem nested : Nested := Branch.nested_of_five Branch.five

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every minimum-order BK9 counterexample contains a K₇. -/
theorem minimum_seven (g : Minimum G) : ∃ Q, G.IsNClique 7 Q := by
  classical
  exact minimum_seven_of_nested nested g

theorem reduction : Reduction := fun _ _ _ _ _ g => minimum_seven g

/-- A largest clique at a global minimum has order exactly seven or eight. -/
theorem minimum_cases (g : Minimum G) :
    ((∃ Q, G.IsNClique 7 Q) ∧ G.CliqueFree 8) ∨
    ((∃ Q, G.IsNClique 8 Q) ∧ G.CliqueFree 9) := by
  classical
  by_cases h : ∃ Q, G.IsNClique 8 Q
  · exact Or.inr ⟨h, g.cliqueFree⟩
  · exact Or.inl ⟨minimum_seven g, fun Q hQ => h ⟨Q, hQ⟩⟩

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

/-- The same theorem on an arbitrary finite vertex type, with no decidability assumptions. -/
theorem seven_of_minimum_order_finite {V : Type*} [Finite V] (G : SimpleGraph V)
    (degree : ∀ v, (G.neighborSet v).ncard ≤ 9) (free : G.CliqueFree 9) (bad : ¬ G.Colorable 8)
    (smaller : ∀ (W : Type) [Finite W] (H : SimpleGraph W), Nat.card W < Nat.card V →
      (∀ w, (H.neighborSet w).ncard ≤ 9) → H.CliqueFree 9 → H.Colorable 8) :
    ∃ Q, G.IsNClique 7 Q := by
  classical
  let := Fintype.ofFinite V
  let e := (Finite.equivFin V).symm
  let H := G.comap e
  let iso := SimpleGraph.Iso.comap e G
  have lift {k : ℕ} {Q} (h : H.IsNClique k Q) : G.IsNClique k (Q.map e.toEmbedding) := by
    refine ⟨?_, by rw [Finset.card_map, h.card_eq]⟩
    intro x hx y hy ne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact h.isClique ha hb (fun eq => ne (congrArg e eq))
  have dh : ∀ v, H.degree v ≤ 9 := by
    intro v
    have d := degree (iso v)
    rwa [SimpleGraph.ncard_neighborSet, iso.degree_eq] at d
  have fh : H.CliqueFree 9 := fun _ h => free _ (lift h)
  have bh : ¬ H.Colorable 8 := fun h => bad (h.of_hom iso.symm.toHom)
  suffices ∃ Q, H.IsNClique 7 Q by
    obtain ⟨Q,h⟩ := this
    exact ⟨_,lift h⟩
  apply seven_of_minimum_order dh fh bh
  intro W _ _ F _ lt d
  apply smaller W F
  · rw [Fintype.card_fin] at lt
    rwa [Nat.card_eq_fintype_card (α := W)]
  · intro w
    rw [SimpleGraph.ncard_neighborSet]
    exact d w

/-- If BK9 fails there is a minimum counterexample containing a seven-clique. -/
theorem obstruction (h : ¬ Statement) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      Minimum H ∧ ∃ Q, H.IsNClique 7 Q := by
  obtain ⟨W,i,_,H,d,m⟩ := exists_minimum h
  exact ⟨W,i,H,d,m,minimum_seven m⟩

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
