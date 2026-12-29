import NestedCuts

/-! # A four-edge cut that does not isolate a single low -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]
    {A S R W M : Finset V} {x : V}

/-- Both shores have at least two vertices. -/
def ProperFour (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) : Prop :=
  ∃ U ⊆ W, 2 ≤ U.card ∧ 2 ≤ (W \ U).card ∧ crossing J U (W \ U) = 4

theorem five_of_no_four (crit : CriticalOn J W) (no : ¬ ProperFour J W)
    (sub : S ⊆ W) (left : 2 ≤ S.card) (right : 2 ≤ (W \ S).card) :
    5 ≤ crossing J S (W \ S) := by
  have ne : (W \ S).Nonempty := card_pos.mp (by omega)
  have lo := crit.cut_sdiff ⟨sub,fun h => (sdiff_nonempty.mp ne) h⟩ (card_pos.mp (by omega))
  exact lt_of_le_of_ne lo (fun eq => no ⟨S,sub,left,right,eq.symm⟩)

theorem five_at_deleted (crit : CriticalOn J (insert x A)) (no : ¬ ProperFour J (insert x A))
    (out : x ∉ A) (sub : S ⊆ A) (size : 2 ≤ S.card) (rest : (A \ S).Nonempty) :
    5 ≤ crossing J S (A \ S) + degIn J S x := by
  have miss : x ∉ S := fun k => out (sub k)
  have eq : insert x A \ S = insert x (A \ S) := by ext; simp; grind
  have fresh : x ∉ A \ S := fun k => out (mem_sdiff.mp k).1
  have two : 2 ≤ (insert x A \ S).card := by
    rw [eq,card_insert_of_notMem fresh]
    exact Nat.succ_le_succ (card_pos.mpr rest)
  have h := five_of_no_four crit no (sub.trans (subset_insert ..)) size two
  rw [eq,crossing,sum_insert fresh,add_comm] at h
  exact h

/-- After deleting x even a singleton shore costs three. -/
theorem three_at_deleted (crit : CriticalOn J (insert x A)) (no : ¬ ProperFour J (insert x A))
    (out : x ∉ A) (cap : degIn J A x ≤ 5)
    (sub : S ⊆ A) (left : S.Nonempty) (right : (A \ S).Nonempty) :
    3 ≤ crossing J S (A \ S) := by
  have bound {U : Finset V} (h : U ⊆ A) (pos : U.Nonempty) (rest : (A \ U).Nonempty) :
      3 ≤ crossing J U (A \ U) ∨ 5 ≤ crossing J U (A \ U) + degIn J U x := by
    by_cases big : 2 ≤ U.card
    · exact .inr (five_at_deleted crit no out h big rest)
    have k : degIn J U x ≤ U.card := card_le_card (filter_subset ..)
    have := cut_at_deleted crit out h pos
    exact .inl (by omega)
  have eq : A \ (A \ S) = S := by ext; simp; grind
  have r := bound (sdiff_subset (s := A) (t := S)) right (by rwa [eq])
  rw [eq,crossing_comm] at r
  have l := bound sub left right
  have add := degIn_union (G := J) (disjoint_sdiff (s := S) (t := A)) x
  rw [union_sdiff_of_subset sub] at add
  omega

/-- On the difference shore charge up to two old exits. A singleton
can pay only one. A larger shore has a cut of at least five. -/
theorem difference_price (crit : CriticalOn J (insert x A)) (no : ¬ ProperFour J (insert x A))
    (out : x ∉ A) (sub : S ⊆ A) (left : S.Nonempty) (right : (A \ S).Nonempty)
    {n : ℕ} (le : n ≤ S.card) :
    5 + min 2 n ≤ crossing J S (A \ S) + degIn J S x + 2 := by
  by_cases size : 2 ≤ S.card
  · have := five_at_deleted crit no out sub size right
    omega
  have := cut_at_deleted crit out sub left
  omega

/-- Two charges in opposite directions. Crossing takes at least nine
return exits. In the nested case the larger shore alone needs five. -/
theorem five_on_replay (crit : CriticalOn J (insert x A)) (no : ¬ ProperFour J (insert x A))
    (out : x ∉ A) (cap : degIn J A x ≤ 5) (s : S ⊆ A) (r : R ⊆ A)
    (hs : S.Nonempty) (hr : R.Nonempty) (ls : (A \ S).Nonempty) (lr : (A \ R).Nonempty)
    (size : 2 ≤ M.card) (small : (M ∪ anchors J (S ∪ R) x).card ≤ 3)
    {a b i k : ℕ} (ii : i ≤ (S \ R).card) (kk : k ≤ (R \ S).card)
    (one : crossing J S (A \ S) + (M \ S).card + 2 ≤ a + min 2 k)
    (two : crossing J R (A \ R) + (M \ R).card + 2 ≤ b + min 2 i) :
    5 ≤ a ∨ 5 ≤ b := by
  by_cases sr : S ⊆ R
  · have := three_at_deleted crit no out cap r hr lr
    rw [sdiff_eq_empty_iff_subset.mpr sr,card_empty] at ii
    omega
  by_cases rs : R ⊆ S
  · have := three_at_deleted crit no out cap s hs ls
    rw [sdiff_eq_empty_iff_subset.mpr rs,card_empty] at kk
    omega
  have l := difference_price crit no out (sdiff_subset.trans s) (sdiff_nonempty.mpr sr)
    (ls.mono (sdiff_subset_sdiff Subset.rfl sdiff_subset)) ii
  have h := difference_price crit no out (sdiff_subset.trans r) (sdiff_nonempty.mpr rs)
    (lr.mono (sdiff_subset_sdiff Subset.rfl sdiff_subset)) kk
  have pay := difference_cuts (G := J) s r
  have budget := row_budget size small
  omega

#print axioms five_on_replay
end ThreeEdges.Support.Policy
