import Hyper.CliqueSetup

/-!
# The set `S` of A-020 §2

For an all-removable five-clique `Q`, each vertex `u` of degree five has exactly one edge `e_u`
that is not a pair inside `Q`, and it meets `Q` only in `u`.  `tails E Q` is the union of the sets
`e_u - u`.

* `tails_notMem`, `tails_rem`, `tails_nonempty`.
* `tails_of_low`: the edge `e_u` of a low `u`, its tail is nonempty and inside `tails E Q`.
* `tails_mono`: in every 5-colouring of the edges avoiding `Q`, all of `tails E Q` has one colour
  `d`, and `d` is blocked at every vertex of `Q`.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

open Classical in
/-- The union of the tails of the extra edges at the degree-five vertices of `Q`. -/
noncomputable def tails (E : Finset (Finset V)) (Q : Finset V) : Finset V :=
  (verts E).filter fun s => ∃ u ∈ Q, hdeg E u = 5 ∧ ∃ e ∈ E, e ∩ Q = {u} ∧ s ∈ e ∧ s ≠ u

theorem mem_tails {Q : Finset V} {s : V} :
    s ∈ tails E Q ↔ ∃ u ∈ Q, hdeg E u = 5 ∧ ∃ e ∈ E, e ∩ Q = {u} ∧ s ∈ e ∧ s ≠ u := by
  simp only [tails, mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨u, hu, h5, e, he, hQ, hs, hsu⟩
    exact ⟨mem_verts.mpr ⟨e, he, hs⟩, u, hu, h5, e, he, hQ, hs, hsu⟩

theorem tails_notMem {Q : Finset V} {s : V} (hs : s ∈ tails E Q) : s ∉ Q := by
  obtain ⟨u, -, -, e, -, hQ, hse, hsu⟩ := mem_tails.mp hs
  intro hsQ
  have : s ∈ e ∩ Q := mem_inter.mpr ⟨hse, hsQ⟩
  rw [hQ, mem_singleton] at this
  exact hsu this

theorem tails_rem (hM : MHyp E) {Q : Finset V} (hQr : ∀ u ∈ Q, Rem E 5 u) {s : V}
    (hs : s ∈ tails E Q) : Rem E 5 s := by
  obtain ⟨u, hu, h5, e, he, hQ, hse, hsu⟩ := mem_tails.mp hs
  exact rem_of_edge hM.wf hM.ncol (hQr u hu) h5.le he (mem_of_inter_eq hQ) hse hsu

/-- An edge meeting `Q` only in the low vertex `u` is the edge of `clique_low_edge`. -/
theorem tails_of_low (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {u : V} (hu : u ∈ Q) (h5 : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ (e.erase u).Nonempty ∧ e.erase u ⊆ tails E Q ∧
      (∀ g ∈ E, g ∩ Q = {u} → g = e) ∧
      ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  obtain ⟨e, he, heQ, huniq⟩ := clique_low_edge hM hQc hQ hQr hu h5
  have hue := mem_of_inter_eq heQ
  refine ⟨e, he, heQ, ?_, ?_, ?_, huniq⟩
  · rw [← card_pos, card_erase_of_mem hue]
    have := hM.wf e he
    omega
  · intro s hs
    exact mem_tails.mpr ⟨u, hu, h5, e, he, heQ, (mem_erase.mp hs).2, (mem_erase.mp hs).1⟩
  · intro g hg hgQ
    rcases huniq g hg (mem_of_inter_eq hgQ) with h | ⟨u', hu', hne, rfl⟩
    · exact h
    · exfalso
      have : u' ∈ ({u, u'} : Finset V) ∩ Q := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgQ, mem_singleton] at this
      exact hne this

theorem tails_nonempty (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : (tails E Q).Nonempty := by
  have h3 := clique_three_low hM hQc hQ hQr
  obtain ⟨u, hu⟩ : (Q.filter fun u => hdeg E u = 5).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨huQ, h5⟩ := mem_filter.mp hu
  obtain ⟨e, -, -, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_low hM hQc hQ hQr huQ h5
  exact ⟨s, hsub hs⟩

/-- In every 5-colouring of the edges avoiding `Q`, the tails have one colour, which is blocked
at every vertex of `Q`. -/
theorem tails_mono (hM : MHyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ (∀ s ∈ tails E Q, c s = d) ∧
      ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  obtain ⟨d, hd, hall⟩ := clique_blocked hM hQc hQ hQr hc1 hc2
  refine ⟨d, hd, fun s hs => ?_, hall⟩
  obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tails.mp hs
  obtain ⟨e', he', he'Q, hcol⟩ := hall u hu
  obtain ⟨e₀, -, -, -, -, key, -⟩ := tails_of_low hM hQc hQ hQr hu h5
  have h1 := key e he heQ
  have h2 := key e' he' he'Q
  rw [h1] at hse
  rw [h2] at hcol
  exact hcol s hse hsu

end BK9.Hyper
