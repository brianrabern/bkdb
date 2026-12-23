import Partition.EdgeRows

/-! # A353 v2 VI §1. Exclusions for the two labels covering a shared triangle -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A K R P Q : Finset V} {i j k x w z u v : V}
  {p : Position V}

theorem Locked.no_hole (l : Locked G p i j A K) (h : Good G p)
    (mem : p.left i = some (R,z)) (hole : Hole p.B p.H x) : ¬ Completes G R x := by
  obtain ⟨P,u,lab,_⟩ := l.second
  exact fun hit => hole.2 ((h.right.label _ _ _ lab).sub (l.contact h mem hit lab))


end BK9.V3.Partition
