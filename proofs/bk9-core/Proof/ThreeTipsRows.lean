import ThreeTipsLeaves

/-! A353 v2 XII §1. The rows at a leaf of the witness remainder. -/

namespace BK9.V3.Partition.ThreeTips
open Finset

variable {V : Type} [DecidableEq V] {G J : SimpleGraph V}
  [DecidableRel J.Adj] {D W U Y : Finset V} {x p q : V}

/-- D is the occupied part of one counted component. -/
structure Remainder (J : SimpleGraph V) [DecidableRel J.Adj] (W Y D : Finset V) (x : V) : Prop where
  crit : CriticalOn J W
  sub : D ⊆ W \ Y
  tips : Y ⊆ W
  size : Y.card = 3
  high : degIn J W x = 5
  cap : ∀ u ∈ D, degIn J W u ≤ 5
  closed : Closed J (W \ Y) D
  one : ∀ u ∈ D, u ≠ x → degIn J Y u ≤ 1
  none : ∀ u ∈ D, J.Adj u x → degIn J Y u = 0

namespace Remainder
variable (r : Remainder J W Y D x)
include r

theorem split (hu : p ∈ D) : degIn J W p = degIn J D p + degIn J Y p := by
  have eq : anchors J (W \ Y) p = anchors J D p := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨h,e⟩ := mem_anchors.mp hv
      exact mem_anchors.mpr ⟨r.closed _ hu _ h e,e⟩
    exact filter_subset_filter _ r.sub
  have k := degIn_union (G := J) (show Disjoint (W \ Y) Y from sdiff_disjoint) p
  rw [sdiff_union_of_subset r.tips,degIn,degIn,eq] at k
  exact k

theorem lower (hu : p ∈ D) : 2 ≤ degIn J D p ∧ (p ≠ x → 3 ≤ degIn J D p) := by
  have eq := r.split hu
  by_cases px : p = x
  · subst p
    have l : degIn J Y x ≤ Y.card := card_le_card (filter_subset ..)
    have := r.size
    have := r.high
    exact ⟨by omega,fun h => (h rfl).elim⟩
  have := r.one _ hu px
  have := r.crit.min_degree (mem_sdiff.mp (r.sub hu)).1
  omega

/-- An occupied end part has a row other than the possible link endpoint
and the exceptional high. Even the high needs two neighbours. -/
theorem full (sub : U ⊆ D) (ne : U.Nonempty) (small : U.card ≤ 4)
    (last : EndPart J D U p q) : U.card = 4 := by
  have two : 2 ≤ U.card := by
    obtain ⟨u,hu⟩ := ne
    have inc : anchors J D u ⊆ insert q (U.erase u) := by
      intro v hv
      obtain ⟨vd,e⟩ := mem_anchors.mp hv
      by_cases vu : v ∈ U
      · exact mem_insert_of_mem (mem_erase.mpr ⟨e.ne.symm,vu⟩)
      exact mem_insert.mpr (.inl (last _ hu _ vd vu e).2)
    have k := (r.lower (sub hu)).1.trans ((card_le_card inc).trans (card_insert_le ..))
    rw [card_erase_of_mem hu] at k
    omega
  have bound (u) (hu : u ∈ U) (diff : u ≠ p) : degIn J D u ≤ U.card - 1 := by
    refine le_trans (b := degIn J U u) (card_le_card ?_) (deg_le_erase hu)
    intro v hv
    obtain ⟨vd,e⟩ := mem_anchors.mp hv
    exact mem_anchors.mpr ⟨by_contra fun no => diff (last _ hu _ vd no e).1,e⟩
  obtain ⟨u,hu,up⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p} : Finset V).card < U.card by simp;omega)
  have := bound u hu (by simpa using up)
  have := (r.lower (sub hu)).1
  have pair : ({p,x} : Finset V).card ≤ 2 := by
    exact (card_insert_le ..).trans (by simp)
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,x} : Finset V).card < U.card by omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  have := bound v hv out.1
  have := (r.lower (sub hv)).2 out.2
  omega

/-- Every row without a link has exactly three internal neighbours
and a single contact with Y, and is low in the witness. -/
theorem row (sub : U ⊆ D) (size : U.card = 4) (hu : p ∈ U)
    (inside : ∀ v ∈ D, J.Adj p v → v ∈ U) (diff : p ≠ x) :
    p ∈ lowPart J 4 W ∧ degIn J Y p = 1 ∧ ∀ v ∈ U, p ≠ v → J.Adj p v := by
  have inc : anchors J D p ⊆ U.erase p := by
    intro v hv
    obtain ⟨vd,e⟩ := mem_anchors.mp hv
    exact mem_erase.mpr ⟨e.ne.symm,inside v vd e⟩
  have k : degIn J D p ≤ (U.erase p).card := card_le_card inc
  have eq := card_erase_of_mem hu
  have a := r.split (sub hu)
  have b := r.one p (sub hu) diff
  have h := (mem_sdiff.mp (r.sub (sub hu))).1
  have c := r.crit.min_degree h
  refine ⟨mem_filter.mpr ⟨h,by omega⟩,by omega,?_⟩
  have all := eq_of_subset_of_card_le inc (show (U.erase p).card ≤ degIn J D p by omega)
  intro v hv pv
  exact (mem_anchors.mp (all.symm ▸ mem_erase.mpr ⟨pv.symm,hv⟩ : v ∈ anchors J D p)).2

theorem rows (sub : U ⊆ D) (ne : U.Nonempty) (small : U.card ≤ 4)
    (last : EndPart J D U p q) :
    U.card = 4 ∧ x ∉ U ∧
      ∀ u ∈ U, u ≠ p → u ∈ lowPart J 4 W ∧ degIn J Y u = 1 ∧
        ∀ v ∈ U, u ≠ v → J.Adj u v := by
  have sz := r.full sub ne small last
  have good (u) (hu : u ∈ U) (up : u ≠ p) := r.row sub sz hu (by
    intro v vd e
    by_contra no
    exact up (last u hu v vd no e).1)
  have out : x ∉ U := by
    intro hx
    obtain ⟨u,hu,n⟩ := exists_mem_notMem_of_card_lt_card
      (show ({p,x} : Finset V).card < U.card from
        lt_of_le_of_lt (card_insert_le ..) (by simp [sz]))
    simp only [mem_insert,mem_singleton,not_or] at n
    obtain ⟨_,one,edges⟩ := good u hu n.1 n.2
    have := r.none u (sub hu) (edges x hx n.2)
    omega
  exact ⟨sz,out,fun u hu up => good u hu up (fun eq => out (eq ▸ hu))⟩

end Remainder
end BK9.V3.Partition.ThreeTips
