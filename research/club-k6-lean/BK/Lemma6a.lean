/-
Lemma 6(a) of Cranston–Rabern (arXiv 1305.3526) in the form used by the history engine
(`research/swap/hist/K2X.md`, section 9(f)).

Core Lean 4 only, no Mathlib.  A graph is a relation `adj` on a type `V` (symmetric, irreflexive);
a vertex set is a predicate; a colouring is a function to a colour type `C`.

STATUS: see `research/club-k6-lean/README.md`.  Do not cite this file as checked unless that README says it compiled.

Informal statement.  Let `c` be a proper colouring of a vertex set `P`, let `{x1, x2, x3} ⊆ P` be a
triangle that is a whole component of `P`, and let `u ∉ P` be a vertex that is not adjacent to `x3`
and has at most two neighbours `y, y'` in `P` outside the triangle.  Then `P ∪ {u}` has a proper
colouring with the same colours.  (`extend_colouring`.)

Consequence (`lemma_6a`): if the uncoloured vertex `u` of a partition of `G - u` into `P0`, `P1`,
`P2` with proper colourings in `C0`, `C1`, `C2` has at most two neighbours in `P0` outside a
triangle component `{x1, x2, x3}` of `P0`, and `G` has no proper colouring with the colours
`C0 ⊕ C1 ⊕ C2`, then `u` is adjacent to `x3`.  With `C0 = C1 = Fin 3`, `C2 = Fin 2` (8 colours)
this is the model fact 6a: adjacent to two vertices of a K3 component, at most 4 neighbours in that
part, hence adjacent to the third.
-/
namespace BK

open Classical

variable {V : Type}

/-- `c` is a proper colouring of the vertex set `S`. -/
def ProperOn {C : Type} (adj : V → V → Prop) (S : V → Prop) (c : V → C) : Prop :=
  ∀ x y, S x → S y → adj x y → c x ≠ c y

/-- Exchange the colours `a` and `b`. -/
noncomputable def swap {C : Type} (a b x : C) : C :=
  if x = a then b else if x = b then a else x

theorem swap_swap {C : Type} (a b x : C) : swap a b (swap a b x) = x := by
  by_cases h1 : x = a
  · by_cases h2 : b = a
    · subst h1
      subst h2
      simp [swap]
    · subst h1
      simp [swap, h2]
  · by_cases h2 : x = b
    · subst h2
      simp [swap, h1]
    · simp [swap, h1, h2]

theorem swap_inj {C : Type} (a b x y : C) (h : swap a b x = swap a b y) : x = y := by
  have hx := swap_swap a b x
  have hy := swap_swap a b y
  rw [h] at hx
  exact hx.symm.trans hy

/-- A colour other than `m` is not sent to `t` by exchanging `m` and `t`. -/
theorem swap_ne_right {C : Type} (m t v : C) (h : v ≠ m) : swap m t v ≠ t := by
  unfold swap
  rw [if_neg h]
  by_cases hv : v = t
  · rw [if_pos hv]
    intro hm
    exact h (hv.trans hm.symm)
  · rw [if_neg hv]
    exact hv

/-- Three distinct colours cannot all lie in a set of two. -/
theorem exists_avoid {C : Type} (a1 a2 a3 b b' : C)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) : ∃ m : C, m ≠ b ∧ m ≠ b' := by
  by_cases h1 : a1 = b ∨ a1 = b'
  · by_cases h2 : a2 = b ∨ a2 = b'
    · refine ⟨a3, ?_, ?_⟩
      · intro h3
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · exact h12 (h1.trans h2.symm)
          · exact h13 (h1.trans h3.symm)
        · rcases h2 with h2 | h2
          · exact h23 (h2.trans h3.symm)
          · exact h12 (h1.trans h2.symm)
      · intro h3
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · exact h12 (h1.trans h2.symm)
          · exact h23 (h2.trans h3.symm)
        · rcases h2 with h2 | h2
          · exact h13 (h1.trans h3.symm)
          · exact h12 (h1.trans h2.symm)
    · exact ⟨a2, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩
  · exact ⟨a1, fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩

/-- The new colouring: `u` gets the colour of `x3`, the triangle keeps its colours, and outside
the triangle the colours `m` and `c x3` are exchanged. -/
noncomputable def recolour {C : Type} (c : V → C) (x1 x2 x3 u : V) (m : C) (z : V) : C :=
  if z = u then c x3
  else if z = x1 ∨ z = x2 ∨ z = x3 then c z
  else swap m (c x3) (c z)

theorem recolour_u {C : Type} (c : V → C) (x1 x2 x3 u : V) (m : C) :
    recolour c x1 x2 x3 u m u = c x3 := by
  unfold recolour
  rw [if_pos (rfl : u = u)]

theorem recolour_in {C : Type} (c : V → C) (x1 x2 x3 u : V) (m : C) (z : V)
    (hzu : z ≠ u) (hT : z = x1 ∨ z = x2 ∨ z = x3) : recolour c x1 x2 x3 u m z = c z := by
  unfold recolour
  rw [if_neg hzu, if_pos hT]

theorem recolour_out {C : Type} (c : V → C) (x1 x2 x3 u : V) (m : C) (z : V)
    (hzu : z ≠ u) (hT : ¬ (z = x1 ∨ z = x2 ∨ z = x3)) :
    recolour c x1 x2 x3 u m z = swap m (c x3) (c z) := by
  unfold recolour
  rw [if_neg hzu, if_neg hT]

/-- The colouring step of Lemma 6(a). -/
theorem extend_colouring {C : Type} (adj : V → V → Prop)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (P : V → Prop) (c : V → C) (hc : ProperOn adj P c)
    (x1 x2 x3 u y y' : V)
    (hx1 : P x1) (hx2 : P x2) (hx3 : P x3)
    (h12 : adj x1 x2) (h13 : adj x1 x3) (h23 : adj x2 x3)
    (hcomp : ∀ z w, P z → P w → (z = x1 ∨ z = x2 ∨ z = x3) → ¬ (w = x1 ∨ w = x2 ∨ w = x3) → ¬ adj z w)
    (hu : ¬ P u) (hux3 : ¬ adj u x3)
    (hout : ∀ z, P z → ¬ (z = x1 ∨ z = x2 ∨ z = x3) → adj u z → z = y ∨ z = y') :
    ∃ c' : V → C, ProperOn adj (fun z => P z ∨ z = u) c' := by
  have h13c : c x1 ≠ c x3 := hc x1 x3 hx1 hx3 h13
  have h23c : c x2 ≠ c x3 := hc x2 x3 hx2 hx3 h23
  have h12c : c x1 ≠ c x2 := hc x1 x2 hx1 hx2 h12
  obtain ⟨m, hmy, hmy'⟩ := exists_avoid (c x1) (c x2) (c x3) (c y) (c y') h12c h13c h23c
  -- a neighbour of u in P does not get the colour of u
  have key : ∀ z, P z → adj u z → recolour c x1 x2 x3 u m z ≠ c x3 := by
    intro z hz huz
    have hzu : z ≠ u := fun h => hu (h ▸ hz)
    by_cases hT : z = x1 ∨ z = x2 ∨ z = x3
    · rw [recolour_in c x1 x2 x3 u m z hzu hT]
      rcases hT with h | h | h
      · rw [h]; exact h13c
      · rw [h]; exact h23c
      · rw [h] at huz; exact absurd huz hux3
    · rw [recolour_out c x1 x2 x3 u m z hzu hT]
      apply swap_ne_right
      rcases hout z hz hT huz with h | h
      · rw [h]; exact fun e => hmy e.symm
      · rw [h]; exact fun e => hmy' e.symm
  refine ⟨recolour c x1 x2 x3 u m, ?_⟩
  unfold ProperOn
  intro a b ha hb hab
  by_cases hau : a = u
  · by_cases hbu : b = u
    · rw [hau, hbu] at hab
      exact absurd hab (irrefl u)
    · have hPb : P b := hb.resolve_right hbu
      rw [hau] at hab
      rw [hau, recolour_u]
      exact fun e => key b hPb hab e.symm
  · have hPa : P a := ha.resolve_right hau
    by_cases hbu : b = u
    · rw [hbu] at hab
      rw [hbu, recolour_u]
      exact key a hPa (symm a u hab)
    · have hPb : P b := hb.resolve_right hbu
      by_cases hTa : a = x1 ∨ a = x2 ∨ a = x3
      · by_cases hTb : b = x1 ∨ b = x2 ∨ b = x3
        · rw [recolour_in c x1 x2 x3 u m a hau hTa, recolour_in c x1 x2 x3 u m b hbu hTb]
          exact hc a b hPa hPb hab
        · exact absurd hab (hcomp a b hPa hPb hTa hTb)
      · by_cases hTb : b = x1 ∨ b = x2 ∨ b = x3
        · exact absurd (symm a b hab) (hcomp b a hPb hPa hTb hTa)
        · rw [recolour_out c x1 x2 x3 u m a hau hTa, recolour_out c x1 x2 x3 u m b hbu hTb]
          exact fun e => hc a b hPa hPb hab (swap_inj m (c x3) (c a) (c b) e)

/-- Glue colourings of three vertex sets that cover `V`, with disjoint colour sets. -/
noncomputable def glue {C0 C1 C2 : Type} (A B : V → Prop) (c0 : V → C0) (c1 : V → C1) (c2 : V → C2)
    (z : V) : Sum C0 (Sum C1 C2) :=
  if A z then Sum.inl (c0 z) else if B z then Sum.inr (Sum.inl (c1 z)) else Sum.inr (Sum.inr (c2 z))

theorem assemble {C0 C1 C2 : Type} (adj : V → V → Prop)
    (A B D : V → Prop) (cover : ∀ z, A z ∨ B z ∨ D z)
    (c0 : V → C0) (h0 : ProperOn adj A c0)
    (c1 : V → C1) (h1 : ProperOn adj B c1)
    (c2 : V → C2) (h2 : ProperOn adj D c2) :
    ∃ c : V → Sum C0 (Sum C1 C2), ∀ x y, adj x y → c x ≠ c y := by
  refine ⟨glue A B c0 c1 c2, ?_⟩
  intro x y hxy
  unfold glue
  by_cases hAx : A x
  · rw [if_pos hAx]
    by_cases hAy : A y
    · rw [if_pos hAy]
      intro h
      exact h0 x y hAx hAy hxy (Sum.inl.inj h)
    · rw [if_neg hAy]
      by_cases hBy : B y
      · rw [if_pos hBy]
        intro h
        cases h
      · rw [if_neg hBy]
        intro h
        cases h
  · rw [if_neg hAx]
    by_cases hBx : B x
    · rw [if_pos hBx]
      by_cases hAy : A y
      · rw [if_pos hAy]
        intro h
        cases h
      · rw [if_neg hAy]
        by_cases hBy : B y
        · rw [if_pos hBy]
          intro h
          exact h1 x y hBx hBy hxy (Sum.inl.inj (Sum.inr.inj h))
        · rw [if_neg hBy]
          intro h
          cases Sum.inr.inj h
    · rw [if_neg hBx]
      have hDx : D x := ((cover x).resolve_left hAx).resolve_left hBx
      by_cases hAy : A y
      · rw [if_pos hAy]
        intro h
        cases h
      · rw [if_neg hAy]
        by_cases hBy : B y
        · rw [if_pos hBy]
          intro h
          cases Sum.inr.inj h
        · rw [if_neg hBy]
          have hDy : D y := ((cover y).resolve_left hAy).resolve_left hBy
          intro h
          exact h2 x y hDx hDy hxy (Sum.inr.inj (Sum.inr.inj h))

/-- **Lemma 6(a).**  `u` is the uncoloured vertex; `P0`, `P1`, `P2` cover the other vertices and
carry proper colourings; `{x1, x2, x3}` is a triangle and a whole component of `P0`; outside it `u`
has at most the neighbours `y`, `y'` in `P0`.  If `G` has no proper colouring with the colours
`C0 ⊕ C1 ⊕ C2`, then `u` is adjacent to `x3`. -/
theorem lemma_6a {C0 C1 C2 : Type} (adj : V → V → Prop)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (P0 P1 P2 : V → Prop) (u : V) (cover : ∀ z, z = u ∨ P0 z ∨ P1 z ∨ P2 z)
    (c0 : V → C0) (h0 : ProperOn adj P0 c0)
    (c1 : V → C1) (h1 : ProperOn adj P1 c1)
    (c2 : V → C2) (h2 : ProperOn adj P2 c2)
    (x1 x2 x3 y y' : V)
    (hx1 : P0 x1) (hx2 : P0 x2) (hx3 : P0 x3)
    (h12 : adj x1 x2) (h13 : adj x1 x3) (h23 : adj x2 x3)
    (hcomp : ∀ z w, P0 z → P0 w → (z = x1 ∨ z = x2 ∨ z = x3) → ¬ (w = x1 ∨ w = x2 ∨ w = x3) → ¬ adj z w)
    (hu : ¬ P0 u)
    (hout : ∀ z, P0 z → ¬ (z = x1 ∨ z = x2 ∨ z = x3) → adj u z → z = y ∨ z = y')
    (hno : ¬ ∃ c : V → Sum C0 (Sum C1 C2), ∀ a b, adj a b → c a ≠ c b) :
    adj u x3 := by
  apply Classical.byContradiction
  intro hux3
  obtain ⟨c0', h0'⟩ := extend_colouring adj symm irrefl P0 c0 h0 x1 x2 x3 u y y'
    hx1 hx2 hx3 h12 h13 h23 hcomp hu hux3 hout
  apply hno
  apply assemble adj (fun z => P0 z ∨ z = u) P1 P2 ?_ c0' h0' c1 h1 c2 h2
  intro z
  rcases cover z with h | h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end BK
