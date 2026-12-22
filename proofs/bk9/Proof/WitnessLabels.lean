import HighSquares
import StaticData

/-! # Construct the high-label interface from the unprotected groups

The two group hypotheses use the notation of StaticData. Only edges
between unprotected highs are required to be internal to groups, and
missing low-low edges within a group are allowed.
-/

namespace BK9.V3
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {P D : Finset (Finset V)}

theorem HighLabels.of_groups
    (fours : ∀ Q ∈ P, Q ⊆ S ∧ Q.card = 4 ∧ CliqueOn G Q)
    (disjoint : ∀ Q ∈ P, ∀ R ∈ P, Q ≠ R → Disjoint Q R)
    (single : ∀ Q ∈ P, ∃ x ∈ Q, x ∈ highs G S ∧ ∀ y ∈ Q, y ∈ highs G S → y = x)
    (gd : ∀ Q ∈ D, ∀ R ∈ D, Q ≠ R → Disjoint Q R)
    (star : ∀ Q ∈ D, ∀ v ∈ Q, v ∈ highs G S → ∀ u ∈ Q, v ≠ u → G.Adj v u)
    (separate : ∀ v ∈ highs G S, ∀ u ∈ highs G S, (∀ Q ∈ P, v ∉ Q) →
      (∀ Q ∈ P, u ∉ Q) → G.Adj v u → u ∈ group D v) : HighLabels G S P := by
  refine ⟨fours,disjoint,?_,?_⟩
  · intro Q hq
    obtain ⟨x,hx,hi,only⟩ := single Q hq
    exact ⟨x,hx,mem_filter.mp hi,fun y hy yh => only y hy (mem_filter.mpr yh)⟩
  · intro a b x ha hb hx oa ob ox ne ax bx
    obtain ⟨Q,hq,aq,xq⟩ := mem_group.mp
      (separate a (mem_filter.mpr ha) x (mem_filter.mpr hx) oa ox ax)
    obtain ⟨R,hr,br,xr⟩ := mem_group.mp
      (separate b (mem_filter.mpr hb) x (mem_filter.mpr hx) ob ox bx)
    have eq : Q = R := by
      by_contra n
      exact Finset.disjoint_left.mp (gd _ hq _ hr n) xq xr
    exact star _ hq _ aq (mem_filter.mpr ha) _ (eq.symm ▸ br) ne

end BK9.V3
