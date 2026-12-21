import Fractional.Transversal
import Fractional.WeightedIT
import Fractional.Star
import Fractional.Separation

/-!
# Fractional independent transversals for four-clique classes

Use the graph of external conflicts on the same carrier. The weighted
transversal theorem applies to every integer objective on its classes.
Separation then realizes the vector of uniform marginals as a rational
convex combination of the independent transversals.
-/

open Finset
namespace FractionalNine

variable {V : Type} [Fintype V] [DecidableEq V]

theorem fourCliqueLaw
    (G : SimpleGraph V) [DecidableRel G.Adj] : ABZ G := by
  classical
  intro M K cliques disj deg
  let U := M.biUnion K
  let H : SimpleGraph V :=
    { Adj := fun v w => G.Adj v w ∧ v ∈ U ∧ w ∈ U ∧ ∀ i ∈ M, v ∈ K i → w ∉ K i
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1,
        fun i hi hw hv => h.2.2.2 i hi hv hw⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have size : ∀ i ∈ M, (K i).card = 4 := fun i hi => (cliques i hi).card_eq
  have cross : ∀ i ∈ M, ∀ v ∈ K i, ∀ w ∈ K i, ¬ H.Adj v w :=
    fun i hi _ hv _ hw h => h.2.2.2 i hi hv hw
  have degree : ∀ v ∈ U, H.degree v ≤ 2 := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    rw [← H.card_neighborFinset_eq_degree]
    refine (card_le_card ?_).trans (deg i hi v hvi)
    intro w hw
    have adj := (H.mem_neighborFinset v w).mp hw
    exact mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr adj.1,
      mem_sdiff.mpr ⟨adj.2.2.1, adj.2.2.2 i hi hvi⟩⟩
  let T := U.powerset.filter (IT.IsIT H M K)
  have support (S : Finset V) : S ∈ T ↔ IT.IsIT H M K S := by
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1, h⟩⟩
  obtain ⟨I, iI, μ, S, hs, he⟩ := law_of_weight T U (fun w => by
    obtain ⟨A, ha, h⟩ := IT.weightedIT H M K (IT.starLemma H M) size disj cross degree w
    exact ⟨A, (support A).mpr ha, h⟩)
  refine ⟨I, iI, μ, S, fun a => ?_, he⟩
  have ha := (support _).mp (hs a)
  refine ⟨ha.1, ?_⟩
  intro v hv w hw hne adj
  refine ha.2.1 v hv w hw ⟨adj, ha.1 hv, ha.1 hw, ?_⟩
  intro i hi hvi hwi
  exact hne ((card_le_one_iff.mp (ha.2.2 i hi).le)
    (mem_inter.mpr ⟨hv, hvi⟩) (mem_inter.mpr ⟨hw, hwi⟩))

end FractionalNine
