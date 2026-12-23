import CriticalCut

/-! # Equality in the four-edge cut bound

Exactly four crossing edges force each edge to forbid a different cyclic
shift. Applying this after aligning one pair of colours gives the full
monochromatic/rainbow dichotomy for all colourings of the two shores.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} {c d : V → ℕ} {e f : V × V}

def MonoEnds (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :=
  ∀ c, FourOn G A c → ∀ e ∈ cutEdges G A B, ∀ f ∈ cutEdges G A B, c e.1 = c f.1

def RainbowEnds (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :=
  ∀ c, FourOn G A c → Set.InjOn (fun e : V × V => c e.1) ↑(cutEdges G A B)

omit [DecidableEq V] in
theorem cutEdges_swap (he : e ∈ cutEdges G A B) : e.swap ∈ cutEdges G B A := by
  obtain ⟨a,b,g⟩ := mem_cutEdges.mp he
  exact mem_cutEdges.mpr ⟨b,a,g.symm⟩

namespace CriticalOn
variable (h : CriticalOn G S) (cov : S = A ∪ B) (four : crossing G A B = 4)
include h cov four

theorem shift_injective (hc : FourOn G A c) (hd : FourOn G B d) :
    Set.InjOn (badShift c d) ↑(cutEdges G A B) := by
  apply card_image_iff.mp
  apply le_antisymm card_image_le
  have le := card_le_card (h.badShifts cov hc hd)
  rwa [card_cutEdges, four, ← card_range 4]

theorem cut_pair (hc : FourOn G A c) (hd : FourOn G B d)
    (he : e ∈ cutEdges G A B) (hf : f ∈ cutEdges G A B) (ne : e ≠ f) :
    c e.1 = c f.1 ↔ d e.2 ≠ d f.2 := by
  obtain ⟨ea,eb,_⟩ := mem_cutEdges.mp he
  obtain ⟨fa,fb,_⟩ := mem_cutEdges.mp hf
  constructor
  · intro u v
    exact ne (h.shift_injective cov four hc hd he hf (by simp only [badShift,u,v]))
  · intro v
    by_contra u
    obtain ⟨g,hg,eg,fg,_⟩ := hd.align eb fb v (hc.bound _ ea) (hc.bound _ fa) u
    apply ne
    apply h.shift_injective cov four hc hg he hf
    simp only [badShift, eg, fg, Nat.add_sub_cancel_left]

theorem mono_right (hc : FourOn G A c)
    (he : e ∈ cutEdges G A B) (hf : f ∈ cutEdges G A B) (diff : c e.1 ≠ c f.1) :
    MonoEnds G B A := by
  intro d hd
  have same {i j : V × V} (hi : i ∈ cutEdges G A B) (hj : j ∈ cutEdges G A B)
      (neq : c i.1 ≠ c j.1) : d i.2 = d j.2 := by
    by_contra no
    exact neq ((h.cut_pair cov four hc hd hi hj (fun eq => neq (eq ▸ rfl))).mpr no)
  have ref (i) (hi : i ∈ cutEdges G B A) : d i.1 = d e.2 := by
    by_cases eq : c i.2 = c e.1
    · exact (same (cutEdges_swap hi) hf (fun t => diff (eq.symm.trans t))).trans
        (same he hf diff).symm
    · exact same (cutEdges_swap hi) he eq
  exact fun i hi j hj => (ref i hi).trans (ref j hj).symm

theorem rainbow_of_mono (dis : Disjoint A B) (left : A.Nonempty) (mono : MonoEnds G B A) :
    RainbowEnds G A B := by
  obtain ⟨d,hd⟩ := h.colour_shore (cov.trans (union_comm ..)) dis.symm left
  intro c hc i hi j hj eq
  by_contra ne
  exact (h.cut_pair cov four hc hd hi hj ne).mp eq
    (mono d hd _ (cutEdges_swap hi) _ (cutEdges_swap hj))

theorem four_cut (dis : Disjoint A B) (left : A.Nonempty) (right : B.Nonempty) :
    (MonoEnds G A B ∧ RainbowEnds G B A) ∨ (MonoEnds G B A ∧ RainbowEnds G A B) := by
  by_cases m : MonoEnds G A B
  · exact .inl ⟨m, h.rainbow_of_mono (cov.trans (union_comm ..))
      ((crossing_comm ..).trans four) dis.symm right m⟩
  · unfold MonoEnds at m
    push Not at m
    obtain ⟨c,hc,i,hi,j,hj,diff⟩ := m
    have mono := h.mono_right cov four hc hi hj diff
    exact .inr ⟨mono, h.rainbow_of_mono cov four dis left mono⟩

end CriticalOn
end BK9.V3
