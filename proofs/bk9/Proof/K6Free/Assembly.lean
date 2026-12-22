import K6Free.States

/-!
# The K₆-free chain: what is proved and what is still assumed

The target is v3 note A-021: a graph with `Δ ≤ 9` and no `K₆` is 8-colourable.

`k6free_colorable` derives that statement from two hypotheses, each an exact part of the notes
that is **not yet formalised**:

* `MatchingTheorem G`: note A-020 for ordinary graphs (which rests on A-019 and A-014 §4).
* `ReferenceState G`: note A-021 §§2–4 (witnesses, clique supports, the reference state).

Everything else, namely A-021 §1, is proved in `K6Free.States`.  No `sorry`, no added axiom.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- The vertices `v` of `J` with `J - v` `k`-colourable. -/
noncomputable def removable (G : SimpleGraph V) (J : Finset V) (k : ℕ) : Finset V :=
  J.filter fun v => ColOn G (J.erase v) k

open Classical in
/-- The *highs* of `J`: removable for five colours, with six neighbours in `J`. -/
noncomputable def highs (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) : Finset V :=
  (removable G J 5).filter fun v => degIn G J v = 6

omit [DecidableRel G.Adj] in
theorem mem_removable {J : Finset V} {k : ℕ} {v : V} :
    v ∈ removable G J k ↔ v ∈ J ∧ ColOn G (J.erase v) k := by
  simp only [removable, mem_filter]

theorem mem_highs {J : Finset V} {v : V} :
    v ∈ highs G J ↔ v ∈ J ∧ ColOn G (J.erase v) 5 ∧ degIn G J v = 6 := by
  simp only [highs, mem_filter, mem_removable, and_assoc]

/-- **Note A-020, for ordinary graphs** (not yet formalised; used as a hypothesis).  If `G[J]` is
not 5-colourable, some vertex is removable, every removable vertex has at most six neighbours in
`J`, and the removable vertices with six neighbours induce a graph of maximum degree at most one,
then `G[J]` contains a `K₆`. -/
def MatchingTheorem (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ J : Finset V, ¬ ColOn G J 5 → (removable G J 5).Nonempty →
    (∀ v ∈ removable G J 5, degIn G J v ≤ 6) →
    (∀ v ∈ highs G J, degIn G (highs G J) v ≤ 1) → ∃ Q ⊆ J, G.IsNClique 6 Q

/-- **Note A-021 §§2–4** (not yet formalised; used as a hypothesis).  For every 8-critical set
that has an optimal state there is an optimal state at which the highs induce a graph of maximum
degree at most one. -/
def ReferenceState (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ U : Finset V, Crit G 8 U → (∃ h A R, Optimal G U h A R) →
    ∃ h A R, Optimal G U h A R ∧
      ∀ v ∈ highs G (insert h A), degIn G (highs G (insert h A)) v ≤ 1

variable [Fintype V] {U A R : Finset V} {h : V}

/-- **A-021 §1, last step.**  Given the matching theorem, at every optimal state some high has at
least two high neighbours. -/
theorem Optimal.exists_high_two (hM : MatchingTheorem G) (hU : Crit G 8 U)
    (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) (ho : Optimal G U h A R) :
    ∃ y ∈ highs G (insert h A), 2 ≤ degIn G (highs G (insert h A)) y := by
  by_contra hno
  push Not at hno
  obtain ⟨Q, -, hQ⟩ := hM (insert h A) (ho.1.not_colOn_left hU)
    ⟨h, mem_removable.mpr ⟨mem_insert_self h A, by
      rw [erase_insert ho.1.notMem_left]; exact ho.1.2.2.2.1⟩⟩
    (fun v hv => by
      obtain ⟨hvJ, hvc⟩ := mem_removable.mp hv
      rcases ho.removable_degree hU hΔ hK hvJ hvc with h5 | h6 <;> omega)
    (fun v hv => by have := hno v hv; omega)
  exact hK Q hQ

/-- A high of an optimal state is the hole of an optimal state with the same `R`, so it has its
own mark there. -/
theorem Optimal.high_mark (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U h A R) {y : V} (hy : y ∈ highs G (insert h A)) :
    Optimal G U y ((insert h A).erase y) R ∧
      ∃ Q ⊆ insert y R, y ∈ Q ∧ G.IsNClique 4 Q ∧ ∀ v ∈ Q, degIn G (insert y R) v = 3 := by
  obtain ⟨hyJ, hyc, hy6⟩ := mem_highs.mp hy
  have ho' := ho.of_high hU hΔ hK hyJ hyc hy6
  exact ⟨ho', ho'.mark hU hΔ hK⟩

/-- **The K₆-free theorem, relative to the two unformalised parts.**  A finite graph with maximum
degree at most nine and no `K₆` is 8-colourable, *provided* the matching theorem (A-020) and the
reference-state argument (A-021 §§2–4) hold for it. -/
theorem k6free_colorable (hM : MatchingTheorem G) (hRef : ReferenceState G)
    (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) : G.Colorable 8 := by
  rw [← colOn_univ_iff]
  by_contra hno
  obtain ⟨U, -, hU⟩ := exists_crit univ hno
  obtain ⟨h, A, R, ho, hmax⟩ := hRef U hU (exists_optimal hU)
  obtain ⟨y, hy, h2⟩ := ho.exists_high_two hM hU hΔ hK
  have := hmax y hy
  omega

end BK9.K6Free
