import DirectLocal

/-! # XIV §4. Geometry used from the original partition. -/
namespace BK9.V3.Direct
open Finset Reverse HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel K.Adj] {S R A B : Finset V}
    {P : Finset (Finset V)} {t : V → Finset V} {m : V → V} {i j a b q y p z : V}

def HasLow (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V) (f : Frame G A q y) :=
  ∃ v ∈ f.E q, v ∈ lowPart J 4 S

/-- The single-display and pair data of FrameTip. The low alternatives
come from the separation of selective initiations. -/
structure Geometry (G J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V)
    (P : Finset (Finset V)) (t : V → Finset V) (m : V → V) where
  frame : ∀ i, i ∈ protectedSet J S P → Frame G (t i) i (m i)
  placed : ∀ i hi, Positioned J S (frame i hi)
  wing : ∀ i hi {v}, HighAt J S v → v ∈ (frame i hi).E i →
    (frame i hi).E i = (frame i hi).E (frame i hi).w → Wing (frame i hi) v
  wing_low : ∀ i hi {v}, HighAt J S v → Wing (frame i hi) v → HasLow J S (frame i hi)
  isolated_low : ∀ i hi, (∀ u ∈ protectedSet J S P, ¬ J.Adj i u) → HasLow J S (frame i hi)
  away : ∀ i hi j hj, (frame i hi).E i ≠ (frame i hi).E (frame i hi).w →
    Away (frame i hi) (frame j hj)
  split : ∀ i hi j hj, Disjoint (display (t i) i (m i)) (display (t j) j (m j)) →
    Disjoint (frame i hi).block (frame j hj).block ∨
    J.Adj i j ∧ Wing (frame i hi) j ∧ Wing (frame j hj) i ∧
    (frame j hj).w ∈ (frame i hi).B ∧ (frame j hj).B ⊆ (frame i hi).block
  adjacent_low : ∀ i hi j hj, J.Adj i j → HasLow J S (frame i hi) ∨ HasLow J S (frame j hj)

omit [Fintype V] [DecidableRel G.Adj] in
theorem Wing.overlap {f : Frame G A q y} {g : Frame G B p z}
    (w : Wing f p) (dis : Disjoint f.block g.block) : False := by
  have sub : f.B ⊆ g.E p := by
    intro x i
    have out := disjoint_left.mp dis (f.wings_sub (mem_union_right _ i))
    exact (g.centre.cover _ g.tip _ (w.hit _ i) (fun j => out (g.middle j))).resolve_left
      (fun j => out (g.wings_sub j))
  have := card_le_card sub
  rw [w.twin.three,g.pair _ g.tip] at this
  omega

namespace Geometry
variable (c : Geometry G J S P t m)
include c

omit [DecidableRel G.Adj] in
theorem link (sub : J ≤ G) (ore : FiveOreOn J S) (r : ProtectedReduction J S P t m K R)
    (hi : i ∈ protectedSet J S P) (hj : j ∈ protectedSet J S P) (n : i ≠ j)
    (ai : a = i ∨ a = m i) (bj : b = j ∨ b = m j) (e : J.Adj a b) :
    ∃ L, Link J S L (c.frame i hi) (c.frame j hj) := by
  obtain ⟨L,h⟩ := pair_reduction r ore hi hj n ai bj e
  exact ⟨L,h.link (card_pair n) sub (mem_insert_self ..) (by simp) n (c.placed i hi) (c.placed j hj)⟩

omit [DecidableRel G.Adj] in
theorem classify (r : ProtectedReduction J S P t m K R)
    (hi : i ∈ protectedSet J S P) (u : a ∈ (c.frame i hi).E i) :
    a ∈ lowPart J 4 S ∨ HighAt J S a := by
  rw [(c.placed i hi).exterior] at u
  have sa := (mem_sdiff.mp (mem_anchors.mp u).1).1
  have := r.original.min_degree sa
  have := r.bound _ sa
  by_cases k : degIn J S a = 4
  · exact .inl (mem_filter.mpr ⟨sa,k⟩)
  exact .inr ⟨sa,by omega⟩

omit [DecidableRel G.Adj] in
theorem diff (hi : i ∈ protectedSet J S P) (hj : j ∈ protectedSet J S P)
    (dis : Disjoint (c.frame i hi).block (c.frame j hj).block)
    (ext : j ∈ (c.frame i hi).E i) :
    (c.frame i hi).E i ≠ (c.frame i hi).E (c.frame i hi).w :=
  fun eq => (c.wing _ hi (mem_protected.mp hj).1 ext eq).overlap dis

theorem protected_apart (g : Minimum G) (sub : J ≤ G) (ore : FiveOreOn J S)
    (r : ProtectedReduction J S P t m K R)
    (hi : i ∈ protectedSet J S P) (hj : j ∈ protectedSet J S P) (e : J.Adj i j) : False := by
  obtain ⟨L,l⟩ := c.link sub ore r hi hj e.ne (.inl rfl) (.inl rfl) e
  rcases c.split i hi j hj l.apart with dis|⟨_,w,u,k,h⟩
  · rcases c.adjacent_low i hi j hj e with ⟨a,ai,al⟩|⟨a,ai,al⟩
    · have ne := c.diff hi hj dis (l.known e)
      exact l.distinct g e dis (c.away _ hi _ hj ne) ne ai al
    have ne := c.diff hj hi dis.symm (l.flip.known e.symm)
    exact l.flip.distinct g e.symm dis.symm (c.away _ hj _ hi ne) ne ai al
  obtain ⟨a,ai,al⟩ := c.wing_low i hi (mem_protected.mp hj).1 w
  obtain ⟨b,bi,bl⟩ := c.wing_low j hj (mem_protected.mp hi).1 u
  exact l.shared g w u k h ai bi (l.left _ ai al) (l.right _ bi bl)

end Geometry
end BK9.V3.Direct
