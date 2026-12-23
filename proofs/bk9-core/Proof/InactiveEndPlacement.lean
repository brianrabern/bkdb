import InactiveMovingFamily
import FixedLabels

/-! The same family supplies the EndPlacement tests of XV §5. Each H
record from any occurrence persists throughout the restricted walks. -/
namespace BK9.V3.Partition
open Finset Static HighLabels Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D I Q : Finset V}
  {P : Finset (Finset V)} {x y u v a b c : V}

namespace MovingSystem
variable (A : MovingSystem G) {s t : A.State} {i h : A.Node}


omit [DecidableRel J.Adj] in
theorem label_book (o : A.occurs s J W P) (hq : Q ∈ P) (t : A.State) :
    ∃ z u, t.val.state.right z = some (Q,u) := by
  obtain ⟨_,d,rfl⟩ := o
  rw [A.right t,← A.right s]
  exact (mem_protectedFours.mp hq).1

omit [DecidableRel J.Adj] in
theorem label_avoids (o : A.occurs s J W P) (hq : Q ∈ P) (i : A.Node) :
    Disjoint Q (A.carrier i) := by
  obtain ⟨z,v,h⟩ := A.label_book o hq s
  exact disjoint_left.mpr fun _ uq hi => A.carrier_off s hi z Q v h uq

theorem fixed_labels : Slots.FixedLabels A.family := by
  intro s t J K W S P R Q U o p hq hu
  obtain ⟨z,v,h⟩ := A.label_book o hq s
  obtain ⟨y,w,k⟩ := A.label_book p hu s
  by_cases eq : z = y
  · subst y
    rw [h] at k
    exact .inl (Prod.mk.inj (Option.some.inj k)).1
  exact .inr (((A.at_state s).stage.tied.stable A.min).right.apart _ _ _ _ _ _ h k eq)

theorem separation : Slots.CandidateSeparation G A.restriction := by
  intro s i h x y xi yh e
  rw [A.occupied_eq] at xi yh
  exact A.same_index (A.pool_sub i (mem_inter.mp xi).1) (mem_inter.mp xi).2
    (A.pool_sub h (mem_inter.mp yh).1) e

theorem end_placement : Slots.EndPlacement A.family where
  separate := A.separation
  opposite := by
    intro s i x occ y out
    rw [A.occupied_eq] at occ
    rw [A.carrier_eq] at out
    exact A.carrier_clique i x (A.pool_carrier i (mem_inter.mp occ).1)
      y (mem_sdiff.mp out).1 (fun eq => (mem_sdiff.mp out).2 (eq ▸ (mem_inter.mp occ).2))
  nonlarge := by
    intro s J W P Q x i o hq xq _
    rw [A.carrier_eq]
    exact disjoint_left.mp (A.label_avoids o hq i) xq
  cap := by
    intro s J W P u a b c i h r _ o hu ab ac bc ai bh cr ua ub uc
    rw [A.occupied_eq] at ai bh cr
    rw [A.carrier_eq,A.carrier_eq,A.carrier_eq]
    exact A.candidate_cap o hu ab ac bc ai bh cr
      ((A.witness o).edges ua) ((A.witness o).edges ub) ((A.witness o).edges uc)

end MovingSystem
end BK9.V3.Partition
