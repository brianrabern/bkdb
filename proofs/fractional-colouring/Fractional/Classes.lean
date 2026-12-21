import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

open Finset

namespace FractionalNine.IT

variable {ι V : Type} [Fintype V] [DecidableEq ι] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset ι) (C : ι → Finset V)

/-- An independent set meeting each class exactly once. -/
def IsIT (T : Finset V) : Prop :=
  T ⊆ I.biUnion C ∧ (∀ v ∈ T, ∀ w ∈ T, ¬ G.Adj v w) ∧ ∀ i ∈ I, (T ∩ C i).card = 1

/-- The form of the Haxell obstruction needed for the weight reduction. -/
def Stars : Prop :=
  ∃ (B : Finset ι) (D Y : Finset V),
    B ⊆ I ∧ D ⊆ B.biUnion C ∧ Y ⊆ D ∧ D.card ≤ 2 * Y.card ∧ Y.card < B.card ∧
    (∀ v ∈ B.biUnion C, ∃ x ∈ D, G.Adj v x) ∧
    (∀ y ∈ Y, (G.neighborFinset y ∩ D).card = 1) ∧
    (∀ v ∈ Y, ∀ w ∈ Y, ¬ G.Adj v w) ∧ (∀ i ∈ I, (Y ∩ C i).card ≤ 1)

def StarLemma (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset ι) : Prop :=
  ∀ (C : ι → Finset V), (∀ i ∈ I, (C i).Nonempty) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j)) →
    (∀ i ∈ I, ∀ v ∈ C i, ∀ w ∈ C i, ¬ G.Adj v w) →
    (∃ T, IsIT G I C T) ∨ Stars G I C

end FractionalNine.IT
