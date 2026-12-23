import HistoriesLift
import Partition.ChangingIndex

/-! VII §§3–4. From an actual use of an index to transport data for its
current occupants. A second index can choose a completely different path. -/

namespace BK9.V3.Histories
open Finset Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q r : Position V} {L K N : Lift V}
  {x y u v d i : V} {D I J R : Finset V}

theorem changing_reach (use : Changing G p D L I) (m : Reverse.Minimum G)
    (g : BK9.V3.Partition.Stage G p D L) (f : FourIndex G L I) (hu : u ∈ L.rows I) :
    ReachUse G (Wide G p) L.state u := by
  by_cases h : Mobile G p D L u
  · obtain ⟨l,r,walk,hit⟩ := h.move m g.tied (f.sub hu)
    exact ⟨_,_,walk,.inl hit⟩
  obtain ⟨K,path,x,y,r,act,eq⟩ := use
  obtain ⟨l,walk⟩ := project m path
  exact ⟨_,_,walk,.inr ⟨x,y,r,act.wide m,eq ▸ remains m path h hu⟩⟩

theorem changing_node (use : Changing G p D L I) (m : Reverse.Minimum G)
    (g : BK9.V3.Partition.Stage G p D L) (f : FourIndex G L I)
    (two : 2 ≤ (mobileRows G p D L I).card)
    (hit : ∃ u ∈ mobileRows G p D L I, G.Adj v u)
    (full : (∀ u ∈ mobileRows G p D L I, G.Adj v u) → OrdinaryData G L.state D v (L.rows I)) :
    Node G (Wide G p) L.state D v (L.rows I) (mobileRows G p D L I) := by
  refine ⟨f.sub,f.four,fun _ hu => changing_reach use m g f hu,fun _ hu => (mem_mobileRows.mp hu).1,
    two,?_,?_,hit,full⟩
  · intro u hu
    obtain ⟨row,mob⟩ := mem_mobileRows.mp hu
    exact mob.move m g.tied (f.sub row)
  intro u hu
  obtain ⟨row,mob⟩ := mem_mobileRows.mp hu
  exact mob.miss m g (f.sub row)

/-- Each B label undergoes exactly the permutation applied to the indices. -/
theorem carry_label (m : Reverse.Minimum G) (path : ReflTransGen (Transit G p D) L K)
    (lab : ∃ z, L.state.left i = some (L.rows I,z)) :
    ∃ z, K.state.left i = some (K.rows I,z) := by
  induction path with
  | refl => exact lab
  | @tail M N path step ih =>
    obtain ⟨z,old⟩ := ih
    obtain ⟨x,y,act,perm⟩ := step
    have w := act.wide m
    have out : x ∉ M.rows I := fun h => (wide m p w).out
      (((act.source.stable m).left.label _ _ _ old).sub h)
    rw [w.book_left,Lift.rows_change perm]
    by_cases hit : y ∈ M.rows I
    · exact ⟨y,by simp [revise,old,hit,image_swap_present out hit]⟩
    exact ⟨z,by simp [revise,old,hit,image_swap_absent out hit]⟩

theorem attached_stays (m : Reverse.Minimum G) (g : BK9.V3.Partition.Stage G p D L)
    (path : ReflTransGen (Transit G p D) L K) (f : FourIndex G L I)
    (h : Attached G L.state.B (L.rows I) u) : Attached G K.state.B (K.rows I) u := by
  have deg : 4 ≤ degIn G L.state.B u := by
    rw [four_degree f.sub f.four h.1]; have := h.2; omega
  have still : ¬ Mobile G p D L u := by
    intro mob
    obtain ⟨l,r,walk,hit⟩ := mob.move m g.tied (f.sub h.1)
    rw [walk.touched (wide m p) m (f.sub h.1) hit] at deg
    omega
  have mem := remains m path still h.1
  obtain ⟨l,walk⟩ := project m path
  have new := (f.walk m path).1
  have le := deg.trans (walk.heavy (wide m p) m (f.sub h.1) deg).2.1.ge
  rw [four_degree new.sub new.four mem] at le
  exact ⟨mem,by omega⟩

end BK9.V3.Histories
