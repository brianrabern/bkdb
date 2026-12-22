import InactiveCandidates
import Partition.SiteActivation

/-! The actual finite Slots.Restriction. The choice of an activation
does not change the pool, the carrier or the reference at an index. -/
namespace BK9.V3.Partition
open Finset Static HighLabels Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D I Q : Finset V}
  {P : Finset (Finset V)} {x y u v a b c : V}

namespace MovingSystem
variable (A : MovingSystem G) {s t : A.State} {i h : A.Node}

noncomputable section

theorem activated (i : A.Node) :
    ∃ (s : A.State) (P : Slots.Site V), MovingSite G A.p A.ref i.val P ∧ P.Activation (A.H s) := by
  obtain ⟨s,J,d,W,x,w,mv,eq⟩ := A.use_at i
  have j := A.at_state s
  exact ⟨s,j.moving_activation A.min (j.witness_descent A.min w) mv eq⟩

def active (i : A.Node) : A.State := (A.activated i).choose

def site (i : A.Node) : Slots.Site V := (A.activated i).choose_spec.choose

theorem site_spec (i : A.Node) : MovingSite G A.p A.ref i.val (A.site i) :=
  (A.activated i).choose_spec.choose_spec.1

theorem activation (i : A.Node) : (A.site i).Activation (A.H (A.active i)) :=
  (A.activated i).choose_spec.choose_spec.2

theorem site_pool (i : A.Node) : (A.site i).pool = A.pool i := (A.site_spec i).pool

theorem site_carrier (i : A.Node) : (A.site i).carrier = A.carrier i := (A.site_spec i).carrier

def restriction : Slots.Restriction A.State A.Node V where
  site := A.site
  separate := by
    intro i h ne
    rw [(A.site_spec i).reference,(A.site_spec h).reference]
    exact A.apart ne
  H := A.H
  moving := A.moving
  high_mem _ _ hx := (mem_sdiff.mp (A.moving_mem hx)).1
  active := A.active
  activation := A.activation
  root := A.start
  reached := A.reached A.site_pool
  release := by
    intro s i x y hx xi yi out
    rw [A.site_pool] at xi yi
    exact A.release hx xi yi out

theorem family_pool (i : A.Node) : A.restriction.family.pool i = A.pool i := A.site_pool i

theorem occupied_eq (s : A.State) (i : A.Node) :
    A.restriction.family.occupied s i = A.pool i ∩ A.H s :=
  congrArg (· ∩ A.H s) (A.site_pool i)

theorem high_iff : A.restriction.family.high s i x ↔ A.moving s x ∧ x ∈ A.pool i := by
  change A.moving s x ∧ x ∈ (A.site i).pool ↔ _
  rw [A.site_pool]

theorem carrier_eq (i : A.Node) : (A.restriction.site i).carrier = A.carrier i :=
  A.site_carrier i

theorem seven_iff : (A.restriction.site i).seven = true ↔ ∃ x ∈ A.ref.rows i.val, Large G x :=
  (A.site_spec i).seven

theorem seven (big : (A.restriction.site i).seven = true) :
    CompleteClass G (A.carrier i) ∧ G.IsNClique 7 (A.carrier i) :=
  A.large_carrier (A.seven_iff.mp big)

theorem four_positions (s : A.State) (i : A.Node) :
    ((A.restriction.site i).carrier \ A.restriction.H s).card = 4 := by
  rw [A.carrier_eq]
  change (A.carrier i \ A.H s).card = 4
  rw [A.carrier_four]
  exact (A.four s i).four.card_eq

end
end MovingSystem
end BK9.V3.Partition
