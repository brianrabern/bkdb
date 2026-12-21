import BK9.Basic

/-! # Independent sets and maximum cardinality -/

open Finset

namespace BK9

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `J` is an independent set. -/
def Indep (G : SimpleGraph V) (J : Finset V) : Prop := ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b

/-- `J` is an independent set of maximum size. -/
structure MaxIndep (G : SimpleGraph V) (J : Finset V) : Prop where
  indep : Indep G J
  maximum : ∀ K, Indep G K → K.card ≤ J.card

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem exists_maxIndep [Fintype V] (G : SimpleGraph V) : ∃ J, MaxIndep G J := by
  classical
  obtain ⟨J, hJ, hmax⟩ := (univ.filter fun J : Finset V => Indep G J).exists_max_image card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, fun a ha => absurd ha (notMem_empty a)⟩⟩
  exact ⟨J, (mem_filter.mp hJ).2, fun K hK => hmax K (mem_filter.mpr ⟨mem_univ K, hK⟩)⟩

omit [DecidableRel G.Adj] in
theorem Indep.insert_of {J : Finset V} (hJ : Indep G J) {v : V} (hv : ∀ u ∈ J, ¬ G.Adj v u) :
    Indep G (insert v J) := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with h1 | h1 <;> rcases mem_insert.mp hb with h2 | h2
  · exact hab.ne (h1.trans h2.symm)
  · exact hv b h2 (h1 ▸ hab)
  · exact hv a h1 (h2 ▸ hab.symm)
  · exact hJ a h1 b h2 hab

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Indep.mono {J K : Finset V} (hJ : Indep G J) (h : K ⊆ J) : Indep G K :=
  fun a ha b hb => hJ a (h ha) b (h hb)

/-- Every vertex outside a maximum independent set has a neighbour in it. -/
theorem MaxIndep.one_le {I : Finset V} (hI : MaxIndep G I) {v : V} (hv : v ∉ I) :
    1 ≤ degIn G I v := by
  by_contra hlt
  have hno : ∀ u ∈ I, ¬ G.Adj v u := fun u hu h =>
    hlt (degIn_pos_iff.mpr ⟨u, hu, h⟩)
  have := hI.maximum _ (hI.indep.insert_of hno)
  rw [card_insert_of_notMem hv] at this
  omega

end BK9
