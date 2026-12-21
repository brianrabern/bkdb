import Fractional

#print axioms FractionalNine.fractional_nine
#print axioms FractionalNine.fractional_separated
#print axioms FractionalNine.weightedReed
#print axioms FractionalNine.rankLaw
#print axioms FractionalNine.witness_block
#print axioms FractionalNine.fourCliqueLaw
#print axioms FractionalNine.IT.starLemma
#print axioms FractionalNine.IT.weightedIT
#print axioms FractionalNine.law_of_weight
#print axioms FractionalNine.complete
#print axioms FractionalNine.ordering
#print axioms FractionalNine.tail_lower

-- Expand the definition of a fractional colouring, retaining the sole external hypothesis.
open FractionalNine
example (ek : MinimalSeparation)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v ≤ 9) (free : G.CliqueFree 9) :
    ∃ (I : Type) (_ : Fintype I) (S : I → Finset V) (p : I → ℚ),
      (∀ i, G.IsIndepSet ↑(S i)) ∧ (∀ i, 0 ≤ p i) ∧
      (∑ i, p i) ≤ 9 - 22630/112121 ∧
      ∀ v, 1 ≤ ∑ i, if v ∈ S i then p i else 0 :=
  fractional_nine ek G deg free

-- The bound on separated graphs has only graph hypotheses.
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v ≤ 9) (free : G.CliqueFree 9)
    (sep : ∀ B, G.IsNClique 8 B → ∀ v ∉ B, ((G.neighborFinset v) ∩ B).card ≤ 1) :
    Covers G (9 - 22630/112121) (fun _ => 1) :=
  fractional_separated G deg free sep
