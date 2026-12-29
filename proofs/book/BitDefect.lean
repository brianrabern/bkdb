import BitCycles
import Excess

/-! # The price of repeated contacts

The bound applies to every assignment of caps on the highs. One
member of each high triangle can have cap two and the other two
cap one. Edges, cycles and fours may occur together.
-/
namespace ThreeEdges.Bits
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static ThreeEdges.Fours ThreeEdges.Cut
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V}

noncomputable def weight (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (p : V → ℕ) (D : Finset V) (x : V) : ℕ :=
  if x ∈ offers G (hi G S) D then min (p x) (degIn G D x) else 0

noncomputable def deficit (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (p : V → ℕ) (D : Finset V) : ℕ :=
  6 - ∑ x ∈ hi G S, weight G S p D x

def Necessary (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  (∀ x ∈ hi G S, degIn G (hi G S) x = 2) →
  (∀ D, Component G (lo G S) D → TwoConnOn G D) →
  ∀ p : V → ℕ, (∀ x ∈ hi G S, ∀ y ∈ hi G S, G.Adj x y → p x + p y ≤ 3) →
    6 ≤ ∑ t : Row G (lo G S), deficit G S p t.val

theorem six_missing (m : Core G S) : Necessary G S := by
  classical
  intro tri comp p budget
  by_contra! few
  have cap (D x) : weight G S p D x ≤ p x := by
    unfold weight; split <;> simp
  apply m.crit.bad
  refine with_slack (L := lo G S) Subset.rfl (fun x a => (tri x a).le)
    (fun x a y b z d => m.cluster x y z (high m a) (high m b) (high m d))
    ?_ (weight G S p) ?_ ?_ ?_ (deficit G S p) (by omega) ?_
  · intro x a
    have h := part (G := G) (S := S) x
    rw [tri x a,(high m a).2] at h
    omega
  · intro D _ x pos
    by_contra n
    simp [weight,n] at pos
  · intro D _ x
    unfold weight; split <;> simp
  · intro x a y b e D _ E _
    exact (Nat.add_le_add (cap D x) (cap E y)).trans (budget _ a _ b e)
  intro D h
  exact ⟨comp D h,by unfold deficit hi; omega⟩

/-- The remaining numerical question, with the triangle obstruction included. -/
def Balance : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), Core G S → 5 < S.card → FiveAcross G S → Necessary G S → Bounds G S

theorem book_of_balance (h : Balance) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k := by
  apply book_of_reduced _ k hk
  intro V ft eq G adj S m big five
  exact h V G S m big five (six_missing m)

end ThreeEdges.Bits
