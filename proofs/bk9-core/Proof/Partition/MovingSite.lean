import Partition.CarrierSize
import Slots.Pools

/-! # A353 v2 XIII §1. Concrete fields of the finite restriction sites -/

namespace BK9.V3.Partition
open Finset Relation Static HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {p : Position V} {D I W : Finset V}
  {l k n : Lift V} {x y : V}

/-- The same reference determines all fields used by the restricted
family. In particular the pool does not depend on a chosen witness. -/
structure MovingSite (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (l : Lift V) (I : Finset V) (P : Slots.Site V) : Prop where
  reference : P.reference = l.rows I
  pool : P.pool = movingPool G p l I
  carrier : P.carrier = movingCarrier G l I
  seven : P.seven = true ↔ ∃ x ∈ l.rows I, Large G x

theorem Joint.pool_large_iff (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W)
    (eq : k.rows I = anchors G k.state.B x) :
    (∃ z ∈ l.rows I, Large G z) ↔ Large G x := by
  obtain ⟨c,xi,y,r,a⟩ := j.moving_index m w hx eq
  refine ⟨?_,fun big => ⟨x,xi,big⟩⟩
  rintro ⟨z,mem,big⟩
  have supp := (c.index m j.stage).support m (actualRows_in j.back I mem)
  rw [eq] at supp
  exact (a.wide m).large_support m supp big

end BK9.V3.Partition
