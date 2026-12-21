import Fractional.Sampling
namespace FractionalNine
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V]

def early (r : V → ℕ) (v : V) [Fintype V] : Finset V := univ.filter (fun x => r x < r v)

def goodEvent (D X : Finset V) (B N : V → Finset V) (t : Finset V) : Prop :=
  Disjoint D t ∧ ∀ x ∈ X, ((B x).filter (fun z => ¬ Disjoint (N z) t)).card ≤ 3

def RankLaw (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : Law I) (r : I → V → ℕ),
    (∀ i, Function.Injective (r i)) ∧
    ∀ (v : V) (D X : Finset V) (B N : V → Finset V), v ∉ D →
      D.card + X.card ≤ 9 →
      (∀ x ∈ X, (B x).card = 7) →
      (∀ x ∈ X, ∀ z ∈ B x, v ∉ N z ∧ (N z).card ≤ 2) →
      (∀ x ∈ X, ∀ z ∈ B x, ∀ w ∈ B x, z ≠ w → Disjoint (N z) (N w)) →
      rankIntegral X.card ≤
        (μ.avg (fun i => if goodEvent D X B N (early (r i) v) then (1 : ℚ) else 0) : ℝ)
end
end FractionalNine
