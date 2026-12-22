import InactiveSites
import ThreeTipsSystem
import MovingFamily

/-! XV §1. The moving family is built from the minimum and an actual
joint maximum. The occurrence predicate and the full restriction are
independent of any terminal partner or subsequent minimum. -/
namespace BK9.V3.Partition
open Finset Static HighLabels Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D I Q : Finset V}
  {P : Finset (Finset V)} {x y u v a b c : V}

namespace MovingSystem
variable (A : MovingSystem G) {s t : A.State} {i h : A.Node}


theorem placement : Slots.NodePlacement G A.restriction where
  clique := by
    intro i
    rw [A.family_pool]
    exact fun _ a _ b => (A.ref_four i).four.isClique (A.pool_sub i a) (A.pool_sub i b)
  seven := by
    intro i _
    rw [A.carrier_eq]
    exact A.carrier_clique i
  four := fun s i _ _ => (A.four_positions s i).ge
  same := by
    intro s x y i h high mem e
    obtain ⟨hx,xi⟩ := A.high_iff.mp high
    rw [A.occupied_eq] at mem
    exact A.same_index (A.pool_sub i xi) (mem_sdiff.mp (A.moving_mem hx)).1
      (A.pool_sub h (mem_inter.mp mem).1) e
  touch := by
    intro s x y i high hit own diff
    obtain ⟨hx,xi⟩ := A.high_iff.mp high
    rw [A.carrier_eq] at hit
    exact A.touch hx xi hit own diff

theorem local_inputs (o : A.occurs s J W P) : Slots.LocalInputs G A.restriction s J W P where
  witness := (A.witness o).enlarge sdiff_subset
  ore := (A.at_state s).witness_ore A.min (A.witness o)
  labels := A.labels o
  fixed := by
    intro Q x i hq xq
    rw [A.family_pool]
    exact A.fixed_label o hq xq i
  moving := by
    intro x high
    have mv := A.of_high o high
    obtain ⟨i,xi⟩ := A.member mv
    exact ⟨i,A.high_iff.mpr ⟨mv,xi⟩⟩
  lone := A.lone_at o
  protected_low := by
    intro x a b u hx ha hb xa ab hu xu y i _ _
    rw [A.carrier_eq]
    exact A.protected_low o hx ha hb xa ab hu xu i
  cap := by
    intro u a b c hu ab ac bc ha hb hc ua ub uc
    obtain ⟨x,hx,i,xi,ui⟩ := A.low_cap o hu ab ac bc ha hb hc ua ub uc
    refine ⟨x,hx,i,?_⟩
    rw [A.family_pool,A.carrier_eq]
    exact ⟨xi,ui⟩

noncomputable def family : Slots.MovingFamily G A.restriction where
  nodes := A.placement
  bound := A.min.degree_le
  primary s := ⟨_,((A.at_state s).stage.tied.stable A.min).primary.flip⟩
  occurs := A.occurs
  present := by
    intro s
    obtain ⟨J,W,P,o,_⟩ := A.present_supported s
    exact ⟨J,W,P,o⟩
  inputs := fun o => A.local_inputs o
  source := by
    intro s x hx
    obtain ⟨J,d,W,P,o,h⟩ := A.source hx
    exact ⟨J,d,W,P,o,h.1⟩

omit [DecidableRel J.Adj] in
theorem family_occurs : A.family.occurs s J W P ↔ A.occurs s J W P := Iff.rfl

theorem no_candidate_low (o : A.family.occurs s J W P) :
    Slots.NoCandidateLow A.restriction J W P := by
  intro x a u hx ha xa hu xu i
  rw [A.family_pool]
  exact A.low_outside_pool o hx ha xa hu xu i

end MovingSystem

theorem moving_family_exists (m : Reverse.Minimum G) :
    ∃ A : MovingSystem G, Nonempty (Slots.MovingFamily G A.restriction) := by
  obtain ⟨A⟩ := MovingSystem.exists_of_minimum m
  exact ⟨A,⟨A.family⟩⟩

end BK9.V3.Partition
