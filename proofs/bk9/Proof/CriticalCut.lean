import AlignColour
import DensityArithmetic

/-! # Edge connectivity of a critical graph

Four cyclic shifts already suffice. Every shift must be forbidden by some
crossing edge and a given edge can forbid only one shift.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} {c d : V → ℕ}

/-- Oriented from A to B. -/
def cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :=
  (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)

omit [DecidableEq V] in
theorem mem_cutEdges {e : V × V} :
    e ∈ cutEdges G A B ↔ e.1 ∈ A ∧ e.2 ∈ B ∧ G.Adj e.1 e.2 := by
  simp only [cutEdges, mem_filter, mem_product, and_assoc]

omit [DecidableEq V] in
theorem card_cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (cutEdges G A B).card = crossing G A B := by
  rw [crossing_comm, cutEdges, card_filter, sum_product]
  simp only [crossing, degIn, anchors, card_filter]

def badShift (c d : V → ℕ) (e : V × V) := (c e.1 + 4 - d e.2) % 4

namespace CriticalOn
variable (h : CriticalOn G S) (cov : S = A ∪ B) (dis : Disjoint A B)
include h cov dis

omit [DecidableRel G.Adj] in
theorem colour_shore (right : B.Nonempty) : ∃ c, FourOn G A c := by
  obtain ⟨v,hv⟩ := right
  have sub : A ⊂ S := by
    rw [cov]
    exact ⟨subset_union_left, fun hh =>
      disjoint_left.mp dis (hh (mem_union_right _ hv)) hv⟩
  obtain ⟨c,b,f⟩ := h.colour_proper sub
  exact ⟨c,b,f⟩

omit dis in
theorem badShifts (hc : FourOn G A c) (hd : FourOn G B d) :
    range 4 ⊆ (cutEdges G A B).image (badShift c d) := by
  intro t ht
  rw [mem_range] at ht
  by_contra miss
  let f (u : V) := (d u + t) % 4
  have cross (u) (hu : u ∈ A) (v) (hv : v ∈ B) (e : G.Adj u v) : c u ≠ f v := by
    intro eq
    apply miss
    refine mem_image.mpr ⟨(u,v), mem_cutEdges.mpr ⟨hu,hv,e⟩, ?_⟩
    have := hd.bound v hv
    change (c u + 4 - d v) % 4 = t
    unfold f at eq
    omega
  have tail (u) (hu : u ∈ S) (out : u ∉ A) : u ∈ B := by
    rw [cov, mem_union] at hu
    exact hu.resolve_left out
  apply h.bad
  refine ⟨fun v => if v ∈ A then c v else f v, ?_, ?_⟩
  · intro u hu
    dsimp only
    split
    · exact hc.bound _ (by assumption)
    · exact Nat.mod_lt _ (by decide)
  · intro u hu v hv e
    by_cases a : u ∈ A <;> by_cases b : v ∈ A <;> simp only [a,b,↓reduceIte]
    · exact hc.valid _ a _ b e
    · exact cross u a v (tail _ hv b) e
    · exact (cross v b u (tail _ hu a) e.symm).symm
    · have ne := hd.valid _ (tail _ hu a) _ (tail _ hv b) e
      have := hd.bound _ (tail _ hu a)
      have := hd.bound _ (tail _ hv b)
      unfold f
      omega

theorem cut_lower (left : A.Nonempty) (right : B.Nonempty) : 4 ≤ crossing G A B := by
  obtain ⟨c,hc⟩ := h.colour_shore cov dis right
  obtain ⟨d,hd⟩ := h.colour_shore (cov.trans (union_comm ..)) dis.symm left
  have le := (card_le_card (h.badShifts cov hc hd)).trans card_image_le
  rwa [card_range, card_cutEdges] at le

omit cov dis in
theorem cut_sdiff (sub : A ⊂ S) (ne : A.Nonempty) : 4 ≤ crossing G A (S \ A) := by
  obtain ⟨v, hv, out⟩ := (ssubset_iff_of_subset sub.1).mp sub
  exact h.cut_lower (union_sdiff_of_subset sub.1).symm disjoint_sdiff ne
    ⟨v, mem_sdiff.mpr ⟨hv,out⟩⟩

end CriticalOn
end BK9.V3
