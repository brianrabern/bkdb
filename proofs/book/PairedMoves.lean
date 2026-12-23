import ReleaseTree

/-! # The same tree argument works for a large release -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


def Movable (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (b : Bool) (x : V) := P.clear G s b x ∨ Large G x

theorem Movable.back (off : P.Movable G s b x) (m : Reverse.Minimum G)
    (cs : P.With G r s) (ct : P.With G r (exchange s b x w))
    (rx : Release G (s b) x) (hit : w ∈ anchors G (s (!b)) x) :
    P.Movable G (exchange s b x w) b w := by
  rcases off with clear | big
  · exact .inl (return_clear cs ct clear
      (Finset.disjoint_right.mp (cs.1 b).1.disj (mem_anchors.mp hit).1))
  have cx : Completes G (anchors G (s (!b)) x) x := fun _ h => (mem_anchors.mp h).2
  exact .inr (big.five m ((rx.face m cs.1).four.insert cx)
    (mem_insert_self ..) (mem_insert_of_mem hit))

/-- Every release sees its opposite carrier, including the reserved case. -/
theorem release_sees (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cs : P.With G r s) (rx : Release G (s b) x) :
    ∀ v ∈ carrier G (anchors G (s (!b)) x), v ≠ x → G.Adj x v := by
  by_cases off : P.clear G s b x
  · exact (recorded m cs (mobile_of_clear m sel.best sel.backed cs rx off) rx).2
  unfold clear at off
  push Not at off
  obtain ⟨A,f,_,xa⟩ := off
  obtain ⟨w,wa⟩ := f.extendsTo
  have q := rx.face m cs.1
  exact fun _ => sees_other m f xa wa q (opposite_mem cs.1 f xa wa)
    (fun _ h => (mem_anchors.mp h).2) ((cs.1 b).1.disj.mono f.sub q.sub)

/-- For a large release the two overlapping sevens confine every
completion to the same eight places. -/
theorem through_movable (m : Reverse.Minimum G) (cs : Complete G s) (a : P.Backed G s)
    (rw : Release G (s b) w) (off : P.Movable G s b w)
    (vs : v ∈ s b) (cv : Completes G (anchors G (s (!b)) w) v)
    (f : Face G (s b) R) (wr : w ∈ R) : v ∈ R := by
  rcases off with clear | big
  · exact through_clear m cs a rw clear vs cv f wr
  obtain ⟨z,c⟩ := f.extendsTo
  have q := rw.face m cs
  have zq := opposite_mem cs f wr c
  have h := (large_pair m big f.four q.four ((cs b).1.disj.mono f.sub q.sub)
    wr zq (fun _ k => (mem_anchors.mp k).2) c).1 _ (q.four.insert cv) (.inr (mem_insert_of_mem zq))
  exact (mem_union.mp (h (mem_insert_self ..))).resolve_right
    (fun e => Finset.disjoint_left.mp (cs b).1.disj vs (q.sub e))

#print axioms release_sees
#print axioms through_movable
end ThreeEdges.Support.Policy
