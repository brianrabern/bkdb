import SplitHighs

/-! # Unchanged terminal displays in the unaffected shore of a reduction -/

namespace BK9.V3.LowTriangle
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T U : Finset V} {x y a b : V}
    [DecidableRel (reduced G S T x y).Adj]
    (d : LowTriangle G S T x y) (h : CriticalOn G S)
include d h

theorem other_terminal (ua : a ∈ rest S T x y) (ub : b ∈ rest S T x y)
    (sub : U ⊆ rest S T x y) :
    LowTriangle G S U a b ↔
      LowTriangle (reduced G S T x y) (insert x (rest S T x y)) U a b := by
  have j := d.reverse_join h
  constructor
  · intro e
    refine ⟨e.size,?_,?_,mem_insert_of_mem ua,mem_insert_of_mem ub,e.ne,
      mt (j.interior _ ua _ ub).mp e.missing,
      fun _ hu => (j.interior _ ua _ (sub hu)).mpr (e.first _ hu),
      fun _ hu => (j.interior _ ub _ (sub hu)).mpr (e.second _ hu)⟩
    · intro w hw
      exact mem_filter.mpr ⟨mem_insert_of_mem (sub hw),
        (j.deg_split_interior (sub hw)).symm.trans (mem_filter.mp (e.low hw)).2⟩
    · exact fun _ hu _ hv ne => (j.interior _ (sub hu) _ (sub hv)).mpr (e.clique _ hu _ hv ne)
  · intro e
    refine ⟨e.size,?_,?_,(mem_sdiff.mp ua).1,(mem_sdiff.mp ub).1,e.ne,
      mt (j.interior _ ua _ ub).mpr e.missing,
      fun _ hu => (j.interior _ ua _ (sub hu)).mp (e.first _ hu),
      fun _ hu => (j.interior _ ub _ (sub hu)).mp (e.second _ hu)⟩
    · intro w hw
      exact mem_filter.mpr ⟨(mem_sdiff.mp (sub hw)).1,
        (j.deg_split_interior (sub hw)).trans (mem_filter.mp (e.low hw)).2⟩
    · exact fun _ hu _ hv ne => (j.interior _ (sub hu) _ (sub hv)).mp (e.clique _ hu _ hv ne)

end BK9.V3.LowTriangle
