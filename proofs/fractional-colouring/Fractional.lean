import Fractional.RankLaw
import Fractional.Rank
import Fractional.Thin
import Fractional.Weighted
import Fractional.FourClique

/-!
# The degree-nine fractional colouring bound

The sole external hypothesis is the separation lemma for a smallest
counterexample. The bound for separated graphs is unconditional.
-/

open Finset
namespace FractionalNine

/-- Every failure has a degree-nine vertex on an eight-clique. This also
checks the degree and clique requirements of the published reduction. -/
theorem witness_block {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ v, G.degree v ≤ 9)
    (free : G.CliqueFree 9) (bad : ¬ Covers G (9-eps) (fun _ => 1)) :
    ∃ B, G.IsNClique 8 B ∧ ∃ v ∈ B, G.degree v = 9 := by
  by_contra h
  apply bad
  apply weightedReed G _ _ (fun _ => zero_le_one) (by decide +kernel)
  intro v C hv hc
  have h₁ := deg v
  have h₂ : ¬9 ≤ C.card := fun h9 => (free.mono h9) C ⟨hc,rfl⟩
  have h₃ : C.card = 8 → G.degree v ≠ 9 := fun h8 h9 => h ⟨C, ⟨hc,h8⟩, v,hv,h9⟩
  simp only [sum_const, nsmul_eq_mul, mul_one, closed,
    card_insert_of_notMem (G.notMem_neighborFinset_self v), G.card_neighborFinset_eq_degree]
  have h₄ : G.degree v + 1 + C.card ≤ 17 := by omega
  refine le_trans (b := (17:ℚ)) ?_ (by decide +kernel)
  exact_mod_cast h₄

/-- Edwards–King Lemma 7, restricted to the outside-neighbour conclusion
and to the single rational value of epsilon used here. -/
def MinimalSeparation : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ 9) → G.CliqueFree 9 →
    (∃ B, G.IsNClique 8 B ∧ ∃ v ∈ B, G.degree v = 9) →
    (¬ Covers G (9-eps) (fun _ => 1)) →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → (∀ w, H.degree w ≤ 9) → H.CliqueFree 9 →
      Covers H (9-eps) (fun _ => 1)) → Separated G

theorem fractional_separated {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ v, G.degree v ≤ 9)
    (free : G.CliqueFree 9) (sep : Separated G) :
    Covers G (9-eps) (fun _ => 1) := by
  have seed := select G deg sep (rankLaw V)
  obtain ⟨p, hp⟩ := rates_of_selection deg sep seed (complete G deg sep (fourCliqueLaw G))
  exact fractional_of_rates (weightedReed G) deg free sep hp

theorem fractional_nine (ek : MinimalSeparation)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v ≤ 9) (free : G.CliqueFree 9) :
    Covers G (9 - 22630/112121) (fun _ => 1) := by
  suffices ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W = n → (∀ w, H.degree w ≤ 9) →
      H.CliqueFree 9 → Covers H (9-eps) (fun _ => 1) from this _ G rfl deg free
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W iW dW H dH hcard hdeg hf
    by_contra hbad
    apply hbad
    refine fractional_separated H hdeg hf
      (ek H hdeg hf (witness_block H hdeg hf hbad) hbad ?_)
    intro X iX dX K dK hlt hdeg' hf'
    exact ih _ (hlt.trans_eq hcard) K rfl hdeg' hf'

end FractionalNine
