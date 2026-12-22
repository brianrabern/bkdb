import Hyper.Low

/-!
# Interface for the returning argument (v3 note A-019 §1, via A-014 §4)

* `mark_both_nbrs`: a nonempty part `I` of a mark that is closed except at one vertex `h ∉ I`
  contains both neighbours of `h`.  (If it contained neither, the mark would split; if exactly one,
  flipping the two colours on `I` would free a colour at `h`.)
* `RetInput E`: what the walk produces.  A low split `(x, A, B)`, the two neighbours `z, z'` of
  `x` on the mark of `A` with `z` low, and a low `y` on the side `B` adjacent to `z` and `z'`.
* `K5Minus E l₁ l₂ l₃ p q`: three pairwise adjacent lows, each adjacent to the two highs `p, q`.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- Let `I` be a nonempty set of vertices of the mark of `F`, not containing the mark vertex `h`,
such that every edge of `F` that meets `I` and avoids `h` lies inside `I`.  Then every neighbour
of `h` lies in `I`. -/
theorem mark_both_nbrs {F : Finset (Finset V)} (hwf : WF F) (hF : ¬ HCol F 2)
    (hopt : ∀ u, Rem F 2 u → hdeg F u ≤ 2) {h : V} (hh : h ∈ markOf F) {I : Finset V}
    (hI : I ⊆ markOf F) (hhI : h ∉ I) (hne : I.Nonempty)
    (hcl : ∀ e ∈ F, h ∉ e → (∃ u ∈ e, u ∈ I) → e ⊆ I) {a : V}
    (ha : ({h, a} : Finset V) ∈ F) (hah : a ≠ h) : a ∈ I := by
  obtain ⟨p, q, hpq, hph, hqh, -, -, hp, hq, hall⟩ := markOf_pair hwf hF hopt hh
  obtain ⟨c, hc1, hc2⟩ := (mem_markOf hwf hF).mp hh
  -- the two neighbours of `h` have different colours in every colouring of `F - h`
  have hdiff : ∀ c : V → ℕ, (∀ v, c v < 2) →
      (∀ e ∈ del F h, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y) → c p ≠ c q := by
    intro c hc1 hc2 heq
    have hlt : 1 - c p < 2 := by omega
    refine hF (hcol_of_free hc1 hc2 hlt fun e he hhe => ?_)
    rcases hall e he hhe with rfl | rfl
    · exact ⟨p, by simp, hph, by have := hc1 p; omega⟩
    · exact ⟨q, by simp, hqh, by have := hc1 p; have := hc1 q; omega⟩
  -- neither neighbour in `I`: the mark splits
  have hsome : p ∈ I ∨ q ∈ I := by
    by_contra hnone
    push Not at hnone
    obtain ⟨w, hw⟩ := hne
    obtain ⟨c₂, h21, h22⟩ := (mem_markOf hwf hF).mp (hI hw)
    have hclosed : ∀ e ∈ F, (∃ u ∈ e, u ∈ I) → e ⊆ I := by
      intro e he hmeet
      refine hcl e he (fun hhe => ?_) hmeet
      obtain ⟨u, hue, hu⟩ := hmeet
      rcases hall e he hhe with rfl | rfl
      · rcases mem_insert.mp hue with rfl | h'
        · exact hhI hu
        · exact hnone.1 (mem_singleton.mp h' ▸ hu)
      · rcases mem_insert.mp hue with rfl | h'
        · exact hhI hu
        · exact hnone.2 (mem_singleton.mp h' ▸ hu)
    refine hF ⟨fun v => if v ∈ I then c v else c₂ v, fun v => ?_, fun e he => ?_⟩
    · by_cases hv : v ∈ I
      · simp only [hv, ite_true]; exact hc1 v
      · simp only [hv, ite_false]; exact h21 v
    · by_cases hmeet : ∃ u ∈ e, u ∈ I
      · have hsub := hclosed e he hmeet
        have hhe : h ∉ e := fun hhe => hhI (hsub hhe)
        obtain ⟨x, hx, y, hy, hxy⟩ := hc2 e (mem_del.mpr ⟨he, hhe⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        simp only [hsub hx, hsub hy, ite_true]
        exact hxy
      · push Not at hmeet
        have hwe : w ∉ e := fun hwe => hmeet w hwe hw
        obtain ⟨x, hx, y, hy, hxy⟩ := h22 e (mem_del.mpr ⟨he, hwe⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        simp only [hmeet x hx, hmeet y hy, ite_false]
        exact hxy
  -- exactly one neighbour in `I`: flip the colours on `I`
  have hboth : p ∈ I ∧ q ∈ I := by
    by_contra hnot
    have hflip : ∀ e ∈ del F h, ∃ x ∈ e, ∃ y ∈ e,
        (if x ∈ I then 1 - c x else c x) ≠ (if y ∈ I then 1 - c y else c y) := by
      intro e he
      obtain ⟨heF, hhe⟩ := mem_del.mp he
      obtain ⟨x, hx, y, hy, hxy⟩ := hc2 e he
      refine ⟨x, hx, y, hy, ?_⟩
      by_cases hmeet : ∃ u ∈ e, u ∈ I
      · have hsub := hcl e heF hhe hmeet
        simp only [hsub hx, hsub hy, ite_true]
        have := hc1 x
        have := hc1 y
        omega
      · push Not at hmeet
        simp only [hmeet x hx, hmeet y hy, ite_false]
        exact hxy
    have hbd : ∀ v, (if v ∈ I then 1 - c v else c v) < 2 := by
      intro v
      have := hc1 v
      split_ifs <;> omega
    have h1 := hdiff c hc1 hc2
    have h2 := hdiff (fun v => if v ∈ I then 1 - c v else c v) hbd hflip
    have hp1 := hc1 p
    have hq1 := hc1 q
    rcases hsome with hpI | hqI
    · have hqI : q ∉ I := fun hqI => hnot ⟨hpI, hqI⟩
      simp only [hpI, hqI, ite_true, ite_false] at h2
      omega
    · have hpI : p ∉ I := fun hpI => hnot ⟨hpI, hqI⟩
      simp only [hpI, hqI, ite_true, ite_false] at h2
      omega
  have hmem : ({h, a} : Finset V) = {h, p} ∨ ({h, a} : Finset V) = {h, q} := hall _ ha (by simp)
  have haux : ∀ r : V, ({h, a} : Finset V) = {h, r} → a = r := by
    intro r hr
    have : a ∈ ({h, r} : Finset V) := hr ▸ (by simp)
    rcases mem_insert.mp this with h' | h'
    · exact absurd h' hah
    · exact mem_singleton.mp h'
  rcases hmem with h' | h'
  · exact haux p h' ▸ hboth.1
  · exact haux q h' ▸ hboth.2

/-- **Output of the walk.**  A low split `(x, A, B)`; the two neighbours `z, z'` of `x` on the
mark of the side `A`, with `z` low; and a low vertex `y` of the side `B` adjacent to both. -/
def RetInput (E : Finset (Finset V)) : Prop :=
  ∃ x A B z z' y, LowSplit E x A B ∧
    z ∈ smark E x A ∧ Low E z ∧ z ≠ x ∧ ({x, z} : Finset V) ∈ E ∧
    z' ∈ smark E x A ∧ z' ≠ x ∧ z' ≠ z ∧ ({x, z'} : Finset V) ∈ E ∧
    Low E y ∧ y ∈ B ∧ ({y, z} : Finset V) ∈ E ∧ ({y, z'} : Finset V) ∈ E

/-- `K₅` minus an edge: lows `l₁, l₂, l₃` pairwise adjacent, each adjacent to the removable
degree-five vertices `p ≠ q`. -/
def K5Minus (E : Finset (Finset V)) (l₁ l₂ l₃ p q : V) : Prop :=
  Low E l₁ ∧ Low E l₂ ∧ Low E l₃ ∧ Rem E 4 p ∧ hdeg E p = 5 ∧ Rem E 4 q ∧ hdeg E q = 5 ∧ p ≠ q ∧
    ({l₁, l₂} : Finset V) ∈ E ∧ ({l₁, l₃} : Finset V) ∈ E ∧ ({l₂, l₃} : Finset V) ∈ E ∧
    ({l₁, p} : Finset V) ∈ E ∧ ({l₂, p} : Finset V) ∈ E ∧ ({l₃, p} : Finset V) ∈ E ∧
    ({l₁, q} : Finset V) ∈ E ∧ ({l₂, q} : Finset V) ∈ E ∧ ({l₃, q} : Finset V) ∈ E

end BK9.Hyper
