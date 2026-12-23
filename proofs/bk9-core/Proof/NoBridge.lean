import CriticalCut

/-! # Deleting a vertex of degree at most five leaves no bridge -/

namespace BK9.V3.CriticalOn
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} {x : V}

theorem erase_cut (h : CriticalOn G S) (hx : x ∈ S) (cap : degIn G S x ≤ 5)
    (cov : S.erase x = A ∪ B) (dis : Disjoint A B) (left : A.Nonempty)
    (right : B.Nonempty) : 2 ≤ crossing G A B := by
  have out : x ∉ A ∪ B := cov ▸ notMem_erase x S
  have na : x ∉ A := fun ha => out (mem_union_left _ ha)
  have nb : x ∉ B := fun hb => out (mem_union_right _ hb)
  have full : S = insert x A ∪ B := by rw [insert_union, ← cov, insert_erase hx]
  have flip : S = insert x B ∪ A := by rw [insert_union, union_comm, ← cov, insert_erase hx]
  have one := h.cut_lower (full.trans (union_comm ..))
    (disjoint_insert_left.mpr ⟨nb,dis⟩).symm right (insert_nonempty ..)
  have two := h.cut_lower (flip.trans (union_comm ..))
    (disjoint_insert_left.mpr ⟨na,dis.symm⟩).symm left (insert_nonempty ..)
  have le := (degIn_mono (G := G) (erase_subset x S) x).trans cap
  rw [cov, degIn_union dis] at le
  have rel := crossing_comm G A B
  unfold crossing at one two rel ⊢
  rw [sum_insert na] at one
  rw [sum_insert nb] at two
  omega

end BK9.V3.CriticalOn
