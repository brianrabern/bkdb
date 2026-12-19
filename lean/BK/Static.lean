/-
Colouring facts used by the history engine as model facts, in core Lean 4 (no Mathlib).
None of them uses minimality of the partition.

* `extend_two_blocks`  (the component form of Lemma 5(a), contrapositive): if a properly coloured set `P`
  splits into two blocks with no edge between them and `u ∉ P` has at most two neighbours in each block,
  then `P ∪ {u}` has a proper colouring with the same colours (at least three colours exist).
  So an uncoloured vertex with at most 4 neighbours in a 3-colourable part that cannot be added to it
  has three neighbours in one component.
* `extend_le_two`  ('col' for a 3-part): at most two neighbours in `P`.
* `extend_le_one`  ('col' for the bipartite part): at most one neighbour in `P`, two colours.
-/
import BK.Lemma6a

namespace BK

open Classical

variable {V : Type}

/-- The colouring used in `extend_two_blocks`. -/
noncomputable def recolour2 {C : Type} (c : V → C) (A : V → Prop) (u : V) (t mA mB : C) (z : V) : C :=
  if z = u then t else if A z then swap mA t (c z) else swap mB t (c z)

theorem extend_two_blocks {C : Type} (adj : V → V → Prop)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (P A : V → Prop) (c : V → C) (hc : ProperOn adj P c)
    (hsplit : ∀ z w, P z → P w → A z → ¬ A w → ¬ adj z w)
    (u a1 a2 b1 b2 : V) (hu : ¬ P u)
    (hA : ∀ z, P z → A z → adj u z → z = a1 ∨ z = a2)
    (hB : ∀ z, P z → ¬ A z → adj u z → z = b1 ∨ z = b2)
    (k1 k2 k3 : C) (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) :
    ∃ c' : V → C, ProperOn adj (fun z => P z ∨ z = u) c' := by
  obtain ⟨mA, hA1, hA2⟩ := exists_avoid k1 k2 k3 (c a1) (c a2) h12 h13 h23
  obtain ⟨mB, hB1, hB2⟩ := exists_avoid k1 k2 k3 (c b1) (c b2) h12 h13 h23
  have hu' : recolour2 c A u k1 mA mB u = k1 := by
    unfold recolour2
    rw [if_pos (rfl : u = u)]
  have hin : ∀ z, z ≠ u → A z → recolour2 c A u k1 mA mB z = swap mA k1 (c z) := by
    intro z hzu hAz
    unfold recolour2
    rw [if_neg hzu, if_pos hAz]
  have hout : ∀ z, z ≠ u → ¬ A z → recolour2 c A u k1 mA mB z = swap mB k1 (c z) := by
    intro z hzu hAz
    unfold recolour2
    rw [if_neg hzu, if_neg hAz]
  have key : ∀ z, P z → adj u z → recolour2 c A u k1 mA mB z ≠ k1 := by
    intro z hz huz
    have hzu : z ≠ u := fun h => hu (h ▸ hz)
    by_cases hAz : A z
    · rw [hin z hzu hAz]
      apply swap_ne_right
      rcases hA z hz hAz huz with h | h
      · rw [h]; exact fun e => hA1 e.symm
      · rw [h]; exact fun e => hA2 e.symm
    · rw [hout z hzu hAz]
      apply swap_ne_right
      rcases hB z hz hAz huz with h | h
      · rw [h]; exact fun e => hB1 e.symm
      · rw [h]; exact fun e => hB2 e.symm
  refine ⟨recolour2 c A u k1 mA mB, ?_⟩
  unfold ProperOn
  intro a b ha hb hab
  by_cases hau : a = u
  · by_cases hbu : b = u
    · rw [hau, hbu] at hab
      exact absurd hab (irrefl u)
    · have hPb : P b := hb.resolve_right hbu
      rw [hau] at hab
      rw [hau, hu']
      exact fun e => key b hPb hab e.symm
  · have hPa : P a := ha.resolve_right hau
    by_cases hbu : b = u
    · rw [hbu] at hab
      rw [hbu, hu']
      exact key a hPa (symm a u hab)
    · have hPb : P b := hb.resolve_right hbu
      by_cases hAa : A a
      · by_cases hAb : A b
        · rw [hin a hau hAa, hin b hbu hAb]
          exact fun e => hc a b hPa hPb hab (swap_inj mA k1 (c a) (c b) e)
        · exact absurd hab (hsplit a b hPa hPb hAa hAb)
      · by_cases hAb : A b
        · exact absurd (symm a b hab) (hsplit b a hPb hPa hAb hAa)
        · rw [hout a hau hAa, hout b hbu hAb]
          exact fun e => hc a b hPa hPb hab (swap_inj mB k1 (c a) (c b) e)

/-- A vertex with at most two neighbours in a properly coloured set can be added to it
(three colours exist). -/
theorem extend_le_two {C : Type} (adj : V → V → Prop)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (P : V → Prop) (c : V → C) (hc : ProperOn adj P c)
    (u a1 a2 : V) (hu : ¬ P u)
    (hnb : ∀ z, P z → adj u z → z = a1 ∨ z = a2)
    (k1 k2 k3 : C) (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) :
    ∃ c' : V → C, ProperOn adj (fun z => P z ∨ z = u) c' :=
  extend_two_blocks adj symm irrefl P (fun _ => True) c hc
    (fun _ _ _ _ _ h => absurd True.intro h) u a1 a2 a1 a2 hu
    (fun z hz _ huz => hnb z hz huz) (fun _ _ h _ => absurd True.intro h) k1 k2 k3 h12 h13 h23

/-- A vertex with at most one neighbour in a properly coloured set can be added to it
(two colours exist). -/
theorem extend_le_one {C : Type} (adj : V → V → Prop)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (P : V → Prop) (c : V → C) (hc : ProperOn adj P c)
    (u a1 : V)
    (hnb : ∀ z, P z → adj u z → z = a1)
    (k1 k2 : C) (h12 : k1 ≠ k2) :
    ∃ c' : V → C, ProperOn adj (fun z => P z ∨ z = u) c' := by
  have ht : ∃ t : C, t ≠ c a1 := by
    by_cases h : k1 = c a1
    · exact ⟨k2, fun e => h12 (h.trans e.symm)⟩
    · exact ⟨k1, h⟩
  obtain ⟨t, ht⟩ := ht
  refine ⟨fun z => if z = u then t else c z, ?_⟩
  unfold ProperOn
  intro a b ha hb hab
  by_cases hau : a = u
  · by_cases hbu : b = u
    · rw [hau, hbu] at hab
      exact absurd hab (irrefl u)
    · have hPb : P b := hb.resolve_right hbu
      rw [hau] at hab
      have hb1 : b = a1 := hnb b hPb hab
      show (if a = u then t else c a) ≠ (if b = u then t else c b)
      rw [if_pos hau, if_neg hbu, hb1]
      exact ht
  · have hPa : P a := ha.resolve_right hau
    by_cases hbu : b = u
    · rw [hbu] at hab
      have ha1 : a = a1 := hnb a hPa (symm a u hab)
      show (if a = u then t else c a) ≠ (if b = u then t else c b)
      rw [if_neg hau, if_pos hbu, ha1]
      exact fun e => ht e.symm
    · have hPb : P b := hb.resolve_right hbu
      show (if a = u then t else c a) ≠ (if b = u then t else c b)
      rw [if_neg hau, if_neg hbu]
      exact hc a b hPa hPb hab

end BK
