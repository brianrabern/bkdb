import Independence

#print axioms BK9.sharp_independence
#print axioms BK9.independence_finite
#print axioms BK9.independence_bound
#print axioms BK9.Counterexample.card_le

-- The statement can be read without any local definition.
example {V : Type*} [Finite V] (G : SimpleGraph V)
    {D : ℕ} (hD : 9 ≤ D) (degree : ∀ v, (G.neighborSet v).ncard ≤ D)
    (free : G.CliqueFree D) :
    Nat.card V ≤ (D - 1) * G.indepNum :=
  BK9.independence_finite G hD degree free

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v ≤ 9) (free : G.CliqueFree 9) :
    Fintype.card V ≤ 8 * G.indepNum :=
  BK9.sharp_independence G le_rfl degree free
#print axioms BK9.equality_example
#print axioms BK9.degree_eight_example
