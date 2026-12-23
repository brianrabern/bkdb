import Six.Exchange

/-! # End blocks for the low vertices

The two-connected list lemma and end-block extraction are adapted from
proofs/bk9-core/Proof/BK9/GallaiForest.lean. The underlying reachability,
list extension and Brooks declarations here come from BK9.Brooks.
-/
open Finset Relation
namespace BK9
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def TwoConnOn (G : SimpleGraph V) (D : Finset V) : Prop :=
  ConnOn G D ∧ ∀ v ∈ D, ConnOn G (D.erase v)

namespace GallaiForest
/-- In a two-connected set, lists of size at least the degree with no colouring are all
equal, and their size is the common degree. -/
theorem lists_equal {B : Finset V} (hB : TwoConnOn G B) (hne : B.Nonempty) {L : V → Finset ℕ}
    (hL : ∀ v ∈ B, degIn G B v ≤ (L v).card) (hno : ¬ ListCol G B L) :
    ∃ S : Finset ℕ, ∀ v ∈ B, L v = S ∧ degIn G B v = S.card := by
  obtain ⟨r, hr⟩ := hne
  have hsub : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → L x ⊆ L y := by
    intro x hx y hy hxy a ha
    by_contra ha'
    exact hno (listCol_of_diff hL hx hy hxy (hB.2 x hx) ha ha')
  have hall : ∀ v, Reach G B r v → L v = L r := by
    intro v h
    induction h with
    | refl => rfl
    | tail h1 h2 ih =>
      have := Reach.mem h1 hr
      rw [← ih]
      exact (hsub _ h2.2 _ this h2.1.symm).antisymm (hsub _ this _ h2.2 h2.1)
  refine ⟨L r, fun v hv => ?_⟩
  have h1 := hall v (hB.1 r hr v hv)
  refine ⟨h1, ?_⟩
  by_contra h
  have := hL v hv
  rw [← h1] at h
  exact hno (listCol_of_surplus hB.1 hL hv (by omega))
end GallaiForest
/-- `B` is an end block of `D`, attached at `b`: it is two-connected with at least two vertices, and
no vertex of `B` other than `b` has a neighbour in `D \ B`.  (`b` need not have one either: `D`
itself is an end block if it is two-connected.) -/
structure EndBlock (G : SimpleGraph V) (D B : Finset V) (b : V) : Prop where
  subset : B ⊆ D
  two_le : 2 ≤ B.card
  twoConn : TwoConnOn G B
  mem : b ∈ B
  closed : ∀ v ∈ B, v ≠ b → ∀ u ∈ D, G.Adj v u → u ∈ B

namespace GallaiForest

open Classical in
/-- The component of `u` in `G[D] - c`, with `c` added back. -/
noncomputable def lobe (G : SimpleGraph V) (D : Finset V) (c u : V) : Finset V :=
  insert c ((D.erase c).filter fun v => Reach G (D.erase c) u v)

omit [DecidableRel G.Adj] in
theorem mem_lobe {D : Finset V} {c u v : V} :
    v ∈ lobe G D c u ↔ v = c ∨ (v ∈ D.erase c ∧ Reach G (D.erase c) u v) := by
  simp only [lobe, mem_insert, mem_filter]

omit [DecidableRel G.Adj] in
theorem lobe_subset {D : Finset V} {c u : V} (hc : c ∈ D) : lobe G D c u ⊆ D := by
  intro v hv
  rcases mem_lobe.mp hv with rfl | ⟨h, -⟩
  · exact hc
  · exact (mem_erase.mp h).2

omit [DecidableRel G.Adj] in
theorem lobe_conn {D : Finset V} (hD : ConnOn G D) {c u : V} (hc : c ∈ D) (hu : u ∈ D.erase c) :
    ConnOn G (lobe G D c u) := by
  have hin : ∀ v, Reach G (D.erase c) u v → Reach G (lobe G D c u) u v := by
    intro v h
    induction h with
    | refl => exact .refl
    | tail h1 h2 ih => exact ih.tail ⟨h2.1, mem_lobe.mpr (Or.inr ⟨h2.2, h1.tail h2⟩)⟩
  refine connOn_of_root (r := u) (mem_lobe.mpr (Or.inr ⟨hu, .refl⟩)) fun v hv => ?_
  rcases mem_lobe.mp hv with rfl | ⟨-, h⟩
  · obtain ⟨k, hk, w, hw, hwK, hkw⟩ := exists_crossing (C := (lobe G D v u).erase v) hD
      ((erase_subset _ _).trans (lobe_subset hc))
      ⟨u, mem_erase.mpr ⟨(mem_erase.mp hu).1, mem_lobe.mpr (Or.inr ⟨hu, .refl⟩)⟩⟩ hc
      (notMem_erase _ _)
    obtain ⟨hk1, hk2⟩ := mem_erase.mp hk
    have hk3 := ((mem_lobe.mp hk2).resolve_left hk1).2
    have hwv : w = v := by
      by_contra h
      have h1 : w ∈ D.erase v := mem_erase.mpr ⟨h, hw⟩
      exact hwK (mem_erase.mpr ⟨h, mem_lobe.mpr (Or.inr ⟨h1, hk3.tail ⟨hkw, h1⟩⟩)⟩)
    subst hwv
    exact (hin k hk3).tail ⟨hkw, hv⟩
  · exact hin v h

omit [DecidableRel G.Adj] in
/-- An end block of a lobe whose other vertices avoid `c` is an end block of `D`. -/
theorem endBlock_of_lobe {D B : Finset V} {c u b : V} (hc : c ∈ D)
    (hB : EndBlock G (lobe G D c u) B b)
    (hr : ∀ v ∈ B, v ≠ b → Reach G ((lobe G D c u).erase c) u v ∧ v ≠ c) :
    EndBlock G D B b ∧ ∀ v ∈ B, v ≠ b → Reach G (D.erase c) u v ∧ v ≠ c := by
  have h1 : ∀ v ∈ B, v ≠ b → Reach G (D.erase c) u v ∧ v ≠ c := fun v hv hvb =>
    ⟨Reach.mono (hr v hv hvb).1 (erase_subset_erase c (lobe_subset hc)), (hr v hv hvb).2⟩
  refine ⟨⟨hB.subset.trans (lobe_subset hc), hB.two_le, hB.twoConn, hB.mem, ?_⟩, h1⟩
  intro v hv hvb w hw hvw
  refine hB.closed v hv hvb w ?_ hvw
  by_cases hwc : w = c
  · exact mem_lobe.mpr (Or.inl hwc)
  · have h2 : w ∈ D.erase c := mem_erase.mpr ⟨hwc, hw⟩
    exact mem_lobe.mpr (Or.inr ⟨h2, (h1 v hv hvb).1.tail ⟨hvw, h2⟩⟩)

omit [DecidableRel G.Adj] in
/-- Every component of `G[D] - c` contains an end block of `D`, up to its attachment. -/
theorem endBlock_in_lobe (D : Finset V) (hD : ConnOn G D) {c u : V} (hc : c ∈ D)
    (hu : u ∈ D.erase c) : ∃ B b, EndBlock G D B b ∧
      ∀ v ∈ B, v ≠ b → Reach G (D.erase c) u v ∧ v ≠ c := by
  induction D using Finset.strongInduction generalizing c u with
  | H D ih =>
    have step : ∀ c ∈ D, ∀ u ∈ D.erase c, lobe G D c u ≠ D → ∃ B b, EndBlock G D B b ∧
        ∀ v ∈ B, v ≠ b → Reach G (D.erase c) u v ∧ v ≠ c := by
      intro c hc u hu hne
      obtain ⟨B, b, hB, hr⟩ := ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨lobe_subset hc, hne⟩)
        (lobe_conn hD hc hu) (mem_lobe.mpr (Or.inl rfl))
        (mem_erase.mpr ⟨(mem_erase.mp hu).1, mem_lobe.mpr (Or.inr ⟨hu, .refl⟩)⟩)
      exact ⟨B, b, endBlock_of_lobe hc hB hr⟩
    by_cases hne : lobe G D c u = D
    swap
    · exact step c hc u hu hne
    have hall : ∀ v ∈ D, v ≠ c → Reach G (D.erase c) u v := by
      intro v hv hvc
      rw [← hne] at hv
      exact ((mem_lobe.mp hv).resolve_left hvc).2
    by_cases h2 : TwoConnOn G D
    · refine ⟨D, c, ⟨Subset.rfl, ?_, h2, hc, fun _ _ _ u hu _ => hu⟩,
        fun v hv hvc => ⟨hall v hv hvc, hvc⟩⟩
      exact one_lt_card.mpr ⟨c, hc, u, (mem_erase.mp hu).2, (mem_erase.mp hu).1.symm⟩
    · have : ∃ c' ∈ D, ¬ ConnOn G (D.erase c') := by
        by_contra hno
        push Not at hno
        exact h2 ⟨hD, hno⟩
      obtain ⟨c', hc', hno⟩ := this
      have hcc : c ≠ c' := by
        rintro rfl
        exact hno (connOn_of_root hu fun v hv => hall v (mem_erase.mp hv).2 (mem_erase.mp hv).1)
      have hcD : c ∈ D.erase c' := mem_erase.mpr ⟨hcc, hc⟩
      have : ∃ x ∈ D.erase c', ¬ Reach G (D.erase c') c x := by
        by_contra hn
        push Not at hn
        exact hno (connOn_of_root hcD hn)
      obtain ⟨x, hx, hcx⟩ := this
      obtain ⟨B, b, hB, hr⟩ := step c' hc' x hx (by
        intro h
        have h1 : c ∈ lobe G D c' x := by rw [h]; exact hc
        exact hcx (Reach.symm ((mem_lobe.mp h1).resolve_left hcc).2 hx))
      refine ⟨B, b, hB, fun v hv hvb => ?_⟩
      have hvc : v ≠ c := by
        rintro rfl
        exact hcx (Reach.symm (hr v hv hvb).1 hx)
      exact ⟨hall v (hB.subset hv) hvc, hvc⟩

end GallaiForest
end BK9
