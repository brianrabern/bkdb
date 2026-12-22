import ColourContraction

/-! # A potential gap for proper subsets of a smallest density counterexample -/

namespace BK9.V3.DensityMinimum
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S R : Finset V} {f : V → V}

/-- A critical subgraph of the colour-class contraction necessarily uses a
representative. Its old vertices are outside R and strictly fewer than S. -/
theorem contracted_witness (m : DensityMinimum G S) (sub : R ⊆ S)
    (large : 5 ≤ R.card) (p : ClassMap G R f) :
    ∃ T ⊆ S \ R, ∃ X ⊆ R.image f, X.Nonempty ∧ T.Nonempty ∧
      ∃ H ≤ contractClasses G R f, CriticalOn H (X ∪ T) ∧ (X ∪ T).card < S.card := by
  classical
  obtain ⟨W, ws, H, le, crit, _⟩ := exists_criticalOn (p.bad m.critical)
  let T := W \ R
  let X := W ∩ R
  have ts : T ⊆ S \ R := by
    intro u hu
    obtain ⟨uw, ur⟩ := mem_sdiff.mp hu
    exact (mem_union.mp (ws uw)).resolve_left (fun h => ur (p.image_sub h))
  have xs : X ⊆ R.image f := by
    intro u hu
    obtain ⟨uw, ur⟩ := mem_inter.mp hu
    exact (mem_union.mp (ws uw)).resolve_right (fun h => (mem_sdiff.mp h).2 ur)
  have join : X ∪ T = W := by ext v; simp only [X, T, mem_inter, mem_sdiff, mem_union]; tauto
  have tne : T.Nonempty := by
    have := card_union_le X T
    rw [join] at this
    have := crit.order_ge
    have := (card_le_card xs).trans p.four
    exact card_pos.mp (by omega)
  have xne : X.Nonempty := by
    by_contra no
    have eq : T = W := by simpa only [not_nonempty_iff_eq_empty.mp no, empty_union] using join
    have subT := sdiff_ssubset sub (card_pos.mp (by omega))
    have tw := m.critical.colour_proper (Finset.ssubset_of_subset_of_ssubset ts subT)
    apply crit.bad
    rw [← eq]
    apply colOn_of_subgraph tw (Subset.rfl)
    intro u hu v hv a
    exact (contractClasses_outside (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2).mp (le a)
  refine ⟨T, ts, X, xs, xne, tne, H, le, ?_⟩
  rw [join]
  exact ⟨crit, lt_of_le_of_lt (card_le_card ws) (p.smaller sub large)⟩

/-- Expanding a critical subgraph of the contraction adds vertices to R and
lowers potential by at least four. -/
theorem extension (m : DensityMinimum G S) (sub : R ⊂ S) (large : 5 ≤ R.card) :
    ∃ Z ⊆ S, R ⊂ Z ∧ potential G Z + 4 ≤ potential G R := by
  classical
  obtain ⟨c, bound, ok⟩ := m.critical.colour_proper sub
  obtain ⟨f, p, _⟩ := (FourOn.mk bound ok).classMap (card_pos.mp (by omega))
  obtain ⟨T, ts, X, xs, xn, tn, H, le, crit, lt⟩ := m.contracted_witness sub.1 large p
  have dis : Disjoint R T := (disjoint_sdiff (s := R) (t := S)).mono_right ts
  obtain ⟨t, ht⟩ := tn
  have strict : R ⊂ R ∪ T := (ssubset_iff_of_subset subset_union_left).mpr
    ⟨t, mem_union_right _ ht, (mem_sdiff.mp (ts ht)).2⟩
  refine ⟨R ∪ T, union_subset sub.1 (ts.trans sdiff_subset), strict, ?_⟩
  have boundH := (m.smaller_order lt crit).upper
  have upper := potential_mono_edges (G := H) (H := contractClasses G R f)
    (X ∪ T) (fun _ _ _ _ a => le a)
  have lower := potential_small (contractClasses G R f) xn ((card_le_card xs).trans p.four)
  have eq := contractClasses_potential (G := G) (f := f) (xs.trans p.image_sub) dis
  omega

/-- For large R the gap from the whole graph follows by iterating extension.
No previously proved global density theorem is needed. -/
theorem potential_gap (m : DensityMinimum G S) {R : Finset V} (sub : R ⊂ S) (large : 5 ≤ R.card) :
    potential G S + 4 ≤ potential G R := by
  obtain ⟨Z, zs, rz, less⟩ := m.extension sub large
  by_cases eq : Z = S
  · exact eq ▸ less
  · have smaller := card_lt_card rz
    have := m.potential_gap (R := Z) (ssubset_of_subset_of_ne zs eq) (by omega)
    omega
termination_by S.card - R.card
decreasing_by
  have := card_lt_card sub
  have := card_lt_card rz
  omega

/-- Every nonempty proper set has potential at least seven, including small sets. -/
theorem proper_lower (m : DensityMinimum G S) (sub : R ⊂ S) (ne : R.Nonempty) :
    7 ≤ potential G R := by
  by_cases h : 5 ≤ R.card
  · have := m.potential_gap sub h
    have := m.large
    omega
  · have := potential_small G ne (by omega)
    omega

end BK9.V3.DensityMinimum
