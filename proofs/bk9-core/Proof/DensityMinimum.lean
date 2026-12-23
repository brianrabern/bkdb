import OreComposition

/-!
# Non-Ore density. Minimal counterexamples and two-vertex separations

Induct first on the size of the support and then on its internal degree sum.
All replacement graphs below are allowed arbitrary maximum degree.
-/

namespace BK9.V3

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The remaining conclusion in the density theorem at k = 5. -/
def DensityBound (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  FiveOreOn G S ∨ potential G S ≤ 2

/-- The second comparison counts edges twice, avoiding division. -/
def degreeSum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∑ v ∈ S, degIn G S v

structure DensityFailure (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop where
  critical : CriticalOn G S
  nonOre : ¬ FiveOreOn G S
  large : 3 ≤ potential G S

/-- A failure of minimum order, then minimum edge count among that order. -/
structure DensityMinimum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop
    extends DensityFailure G S where
  smaller : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (T : Finset V),
    T.card < S.card ∨ T.card = S.card ∧ degreeSum H T < degreeSum G S →
    CriticalOn H T → DensityBound H T

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {S T : Finset V}

theorem DensityBound.upper (h : DensityBound G S) : potential G S ≤ 5 := by
  rcases h with h | h
  · exact h.potential_five.le
  · omega

omit [DecidableRel H.Adj] in
theorem DensityFailure.minimum (h : DensityFailure G S) :
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj) (A : Finset V), DensityMinimum J A := by
  classical
  let P (n : ℕ) := ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj) (A : Finset V),
    DensityFailure J A ∧ A.card = n
  have p : ∃ n, P n := ⟨S.card, G, _, S, h, rfl⟩
  obtain ⟨J, dJ, A, fail, size⟩ := Nat.find_spec p
  let Q (m : ℕ) := ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj) (B : Finset V),
    DensityFailure K B ∧ B.card = Nat.find p ∧ degreeSum K B = m
  have q : ∃ m, Q m := ⟨_, J, dJ, A, fail, size, rfl⟩
  obtain ⟨K, dK, B, bad, order, deg⟩ := Nat.find_spec q
  refine ⟨K, dK, B, bad, ?_⟩
  intro H inst T lt crit
  by_contra no
  have counter : DensityFailure H T := by
    refine ⟨crit, fun ore => no (.inl ore), ?_⟩
    have : ¬ potential H T ≤ 2 := fun le => no (.inr le)
    omega
  rcases lt with lt | ⟨eq, lt⟩
  · have := Nat.find_min' p (m := T.card) ⟨H, inst, T, counter, rfl⟩
    omega
  · have := Nat.find_min' q (m := degreeSum H T)
      ⟨H, inst, T, counter, eq.trans order, rfl⟩
    omega

namespace DensityMinimum

variable (m : DensityMinimum G S)

theorem smaller_order (m : DensityMinimum G S) (lt : T.card < S.card)
    (crit : CriticalOn H T) : DensityBound H T := m.smaller H T (.inl lt) crit

/-- A smallest counterexample admits no decomposition into two smaller critical
children. In particular the assertion imposes no degree bound on the split vertex. -/
theorem no_join (m : DensityMinimum G S)
    {F K : SimpleGraph V} {A B : Finset V} {x y : V}
    (j : OreJoin G S F A K B x y) (edge : CriticalOn F A) (split : CriticalOn K (insert x B)) :
    False := by
  classical
  have left : A.card < S.card := by
    obtain ⟨v, hv, _⟩ := j.first
    rw [j.support, card_union_of_disjoint j.disjoint]
    have := card_pos.mpr (show B.Nonempty from ⟨v,hv⟩)
    omega
  have right : (insert x B).card < S.card := by
    have incl : ({x,y} : Finset V) ⊆ A := insert_subset j.hx (singleton_subset_iff.mpr j.hy)
    have two := card_le_card incl
    rw [card_pair j.ne] at two
    have := j.size
    omega
  have a := m.smaller_order left edge
  have b := m.smaller_order right split
  have := j.potential_join
  have := m.large
  have := a.upper
  have := b.upper
  rcases a with a | a <;> rcases b with b | b
  · exact m.nonOre (.join j a b)
  all_goals omega

end DensityMinimum
end BK9.V3
