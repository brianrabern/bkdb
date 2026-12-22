import InactiveNodes
import InactiveOre
import Partition.MovingCarrier

/-! XV §1. All indices use the same reference and the full family of
actual occurrences. Candidate pools and carriers are fixed across turns. -/
namespace BK9.V3.Partition
open Finset Static HighLabels Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D I Q : Finset V}
  {P : Finset (Finset V)} {x y u v a b c : V}

namespace MovingSystem
variable (A : MovingSystem G) {s t : A.State} {i h : A.Node}


noncomputable abbrev pool (i : A.Node) := movingPool G A.p A.ref i.val
noncomputable abbrev carrier (i : A.Node) := movingCarrier G A.ref i.val

theorem descent (o : A.occurs s J W P) : Descent G J s.val.state A.D W :=
  (A.at_state s).witness_descent A.min o.1

theorem pool_sub (i : A.Node) : A.pool i ⊆ A.ref.rows i.val := movingPool_sub

theorem member (hx : A.moving s x) : ∃ i : A.Node, x ∈ A.pool i := by
  obtain ⟨i,_,eq⟩ := A.origin hx
  obtain ⟨J,d,W,w,mv⟩ := hx
  exact ⟨i,(A.at_state s).moving_member A.min w mv eq⟩

theorem candidate_row (hx : A.moving s x) (xi : x ∈ A.pool i) :
    s.val.rows i.val = anchors G s.val.state.B x := A.row_eq hx (A.pool_sub i xi)

theorem pool_unique (xi : x ∈ A.pool i) (xh : x ∈ A.pool h) : i = h :=
  A.one_index (A.pool_sub i xi) (A.pool_sub h xh)

theorem release (hx : A.moving s x) (xi : x ∈ A.pool i)
    (yi : y ∈ A.pool i) (out : y ∉ A.H s) :
    ∃ t : A.State, A.H t = insert y ((A.H s).erase x) := by
  have eq := A.candidate_row hx xi
  obtain ⟨J,d,W,w,mv⟩ := hx
  have turn := (A.at_state s).moving_release A.min w mv eq yi out
  exact ⟨⟨_,s.property.tail turn⟩,rfl⟩

theorem carrier_at (s : A.State) (i : A.Node) :
    A.carrier i = movingCarrier G s.val i.val := by
  obtain ⟨t,J,d,W,x,w,mv,eq⟩ := A.use_at i
  have j := A.at_state t
  exact j.stage.carrier_eq A.min (A.four t i) eq (off_high_iff.mp (mem_movingHighs.mp mv)).2
    j.back (A.between t s)

theorem carrier_off (s : A.State) (hit : u ∈ A.carrier i) : Off s.val.state.right u := by
  rw [A.carrier_at s i] at hit
  exact (mem_movingCarrier.mp hit).2

theorem current_sub (s : A.State) (i : A.Node) : s.val.rows i.val ⊆ A.carrier i := by
  rw [A.carrier_at s i]
  exact fun _ h => mem_movingCarrier.mpr ⟨Or.inl h,(A.at_state s).stage.off_B A.min
    ((A.four s i).sub h)⟩

theorem pool_carrier (i : A.Node) : A.pool i ⊆ A.carrier i :=
  fun _ h => mem_movingCarrier.mpr ⟨Or.inl (A.pool_sub i h),A.joint.base.off_B A.min
    ((A.ref_four i).sub (A.pool_sub i h))⟩

theorem carrier_iff (own : u ∈ A.H s) :
    u ∈ A.carrier i ↔ Completes G (s.val.rows i.val) u ∧ Off s.val.state.right u := by
  refine ⟨fun h => ⟨A.completes (mem_movingCarrier.mp h).1 own,A.carrier_off s h⟩,?_⟩
  rw [A.carrier_at s i]
  exact fun h => mem_movingCarrier.mpr ⟨Or.inr h.1,h.2⟩

theorem fixed_label (o : A.occurs s J W P) (hq : Q ∈ P) (uq : u ∈ Q) (i : A.Node) :
    u ∉ A.pool i := by
  rw [(A.occurs_iff.mp o).2] at hq
  obtain ⟨⟨z,v,h⟩,_⟩ := mem_protectedFours.mp hq
  exact fun hi => A.carrier_off s (A.pool_carrier i hi) z Q v h uq

theorem carrier_four (s : A.State) (i : A.Node) :
    A.carrier i \ A.H s = s.val.rows i.val := by
  have j := A.at_state s
  have f := A.four s i
  apply Subset.antisymm
  · intro u hu
    obtain ⟨mem,out⟩ := mem_sdiff.mp hu
    have own := (j.stage.tied.filled u).resolve_right out
    rw [A.carrier_at s i] at mem
    exact (mem_movingCarrier.mp mem).1.resolve_right fun full =>
      (j.stage.tied.stable A.min).primary.left _ (insert_subset own f.sub) (f.four.insert full)
  exact fun _ h => mem_sdiff.mpr ⟨A.current_sub s i h,
    disjoint_left.mp (j.stage.tied.stable A.min).primary.disj (f.sub h)⟩

theorem touch (hx : A.moving s x) (xi : x ∈ A.pool i)
    (hit : u ∈ A.carrier i) (own : u ∈ A.H s) (diff : x ≠ u) : G.Adj x u := by
  have eq := A.candidate_row hx xi
  obtain ⟨J,d,W,w,mv⟩ := hx
  have hi := (mem_movingHighs.mp mv).1
  have full := (A.carrier_iff own).mp hit
  rw [eq] at full
  have sub := (w.enlarge sdiff_subset).completion_group A.min (A.at_state s).stage.tied hi.1 hi.2.ge
  exact w.edges (sub.2.2 u (mem_completions.mpr full.1) diff)

end MovingSystem
end BK9.V3.Partition
