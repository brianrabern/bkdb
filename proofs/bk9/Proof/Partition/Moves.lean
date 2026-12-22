import Partition.Shrink

/-! # A353 v2 V §§2–4. The combined finite transition system -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q : Position V}

omit [Fintype V] in
@[simp] theorem Position.flip_flip (p : Position V) : p.flip.flip = p := by
  simp [Position.flip,image_image,Function.comp_def]

theorem Ready.unflip (h : Ready G p.flip) : Ready G p := by
  simpa using h.flip

def OptionalMove (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) : Prop :=
  Exchange G p q ∨ Extra G p q ∨ Shrink G p q

theorem OptionalMove.ready (step : OptionalMove G p q) (m : Reverse.Minimum G)
    (h : Ready G p) : Ready G q := by
  rcases step with ex | other | shrink
  · exact ex.ready m h
  · exact other.ready m h
  exact shrink.ready m h

def Move (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) : Prop :=
  Preliminary G p q ∨ OptionalMove G p q ∨ OptionalMove G p.flip q.flip

theorem Move.ready (step : Move G p q) (m : Reverse.Minimum G) (h : Ready G p) :
    Ready G q := by
  rcases step with old | left | right
  · exact old.ready m h
  · exact left.ready m h
  exact (right.ready m h.flip).unflip

theorem preliminary_class (m : Reverse.Minimum G) :
    ∃ p r, Ready G p ∧ First G p.B p.H ∧ p.marks = ∅ ∧
      ReflTransGen (Move G) p r ∧ Terminal (Move G) r ∧
      ∀ q, ReflTransGen (Move G) r q → Ready G q := by
  exact terminal_system m (fun s t => OptionalMove G s t ∨ OptionalMove G s.flip t.flip)
    (fun _ _ h step => Move.ready (Or.inr step) m h)

end BK9.V3.Partition
