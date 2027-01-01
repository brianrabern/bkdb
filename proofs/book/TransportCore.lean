import TransportUnion
import HoleArrangement

/-! # An intrinsic exit count for each fixed core -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable {p : V → V} {F : SimpleGraph V}
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (path : ReflTransGen (P.Move G r K b) s t)
    (cur : (P.chosen G r).current K s) (now : (P.chosen G r).current K t)
    (q : Projection G s t b p)

omit [DecidableRel J.Adj] in
include m sel sink path cur now q in
/-- Each occurrence of the same fixed part has the same support
after matching the releases, even if the critical edges differ. -/
theorem Projection.identifies (j : Witness G (s b) J W) (f : Witness G (t b) F T)
    (eq : W ∩ fixed G s b = T ∩ fixed G t b) : shadow (t b) p W = T := by
  have pin : shadow (t b) p W ∩ fixed G t b = T ∩ fixed G t b := q.shadow_fixed.trans eq
  have a : Base G (s b) (· ∈ W) := fun _ k => ⟨J,W,j,k,fun _ z => z⟩
  have g := q.guards m sel sink path cur a
  ext x
  by_cases z : x ∈ fixed G t b
  · simpa [z] using Finset.ext_iff.mp pin x
  constructor
  · intro h
    obtain ⟨xt,xw⟩ := mem_shadow.mp h
    have rx : Release G (s b) (p x) := by_contra fun k =>
      z ((q.fixed_iff x xt).mp (mem_filter.mpr ⟨q.maps _ xt,k⟩))
    obtain ⟨y,u,e⟩ := touches_fixed m sel cur j xw rx
    obtain ⟨yw,ys⟩ := mem_inter.mp u
    obtain ⟨yt,yf⟩ := mem_inter.mp (eq.le u)
    have adj := q.reflect m sel sink path xt (f.sub yt) (fun k => (z k).elim)
      (fun _ => ⟨⟨J,W,j,yw⟩,F,T,f,yt⟩) (by rwa [q.pin_fixed yf])
    exact release_closed m now f yt yf (by_contra fun k => z (mem_filter.mpr ⟨xt,k⟩)) adj.symm
  intro h
  obtain ⟨y,u,e⟩ := touches_fixed m sel now f h
    (by_contra fun k => z (mem_filter.mpr ⟨f.sub h,k⟩))
  obtain ⟨l,k⟩ := mem_inter.mp (pin.ge u)
  exact g.stay y l k x (f.sub h) e.symm (.inl z)

omit [DecidableRel J.Adj] in
include m sel sink path cur now in
theorem fixed_exit_count (j : Witness G (s b) J W) (f : Witness G (t b) F T)
    (eq : W ∩ fixed G s b = T ∩ fixed G t b) : exits G t b T T = exits G s b W W := by
  obtain ⟨p,q⟩ := sink_projection m sel sink path
  have a : Base G (s b) (· ∈ W) := fun _ k => ⟨J,W,j,k,fun _ z => z⟩
  have mass := q.exits_shadow m sel sink path cur now a j.sub
  have empty : W ∩ P.holes G r K t b = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v k
    obtain ⟨vw,h⟩ := mem_inter.mp k
    obtain ⟨vf,u,d,lt⟩ := mem_filter.mp h
    have vt := (mem_inter.mp (eq.le (mem_inter.mpr ⟨vw,q.same.le vf⟩))).1
    exact lt.not_ge (seen_top m sel (sink_again sink path) d vf ⟨F,T,f,vt⟩)
  simpa only [q.identifies m sel sink path cur now j f eq,empty,card_empty,add_zero] using mass

/-- A witness somewhere in the sink, recorded only by its fixed
part and its exit count. -/
def Recorded (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (t : Sides V) (b : Bool) (D : Finset V) (n : ℕ) :=
  ∃ s, ReflTransGen (P.Move G r K b) t s ∧ (P.chosen G r).current K s ∧
    ∃ J W, Witness G (s b) J W ∧ W ∩ fixed G s b = D ∧ exits G s b W W = n

variable {n k : ℕ}

include m sel sink in
theorem Recorded.unique (a : P.Recorded G r K s b D n) (c : P.Recorded G r K s b D k) : n = k := by
  obtain ⟨u,pu,y,J,W,j,f,rfl⟩ := a
  obtain ⟨v,pv,z,I,T,i,g,rfl⟩ := c
  exact fixed_exit_count m sel (sink_again sink pv) ((sink _ pv).trans pu) z y i j (g.trans f.symm)

include cur in
theorem InCatalogue.recorded (a : P.InCatalogue G r K s b D) :
    ∃ n, P.Recorded G r K s b D n := by
  obtain ⟨t,h,c⟩ := a
  have y : (P.chosen G r).current K t := by
    cases h with
    | refl => exact cur
    | tail _ e => obtain ⟨_,_,_,_,_,_,rfl,u⟩ := e; exact u
  obtain ⟨T,k,I,g,j,_⟩ := exists_criticalOn c.bad
  have f : Witness G (t b) I T :=
    ⟨k.trans (union_subset sdiff_subset (c.sub.trans (filter_subset ..))),g,j⟩
  refine ⟨_,t,h,y,I,T,f,?_,rfl⟩
  have sub : T ∩ fixed G t b ⊆ D := fun _ i => (mem_union.mp (k (mem_inter.mp i).1)).resolve_left
    fun p => (mem_sdiff.mp p).2 (mem_inter.mp i).2
  apply eq_of_subset_of_card_le sub
  by_contra! less
  apply j.bad
  apply colOn_of_subgraph (c.proper _ (ssubset_of_subset_of_ne sub (ne_of_lt less ∘ congrArg card))) _
    (fun _ _ _ _ e => g e)
  intro v l
  by_cases h : v ∈ fixed G t b
  · exact mem_union_right _ (mem_inter.mpr ⟨l,h⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨f.sub l,h⟩)

include m sel sink cur in
theorem Recorded.draw (a : P.Recorded G r K s b D n) :
    ∃ A, A ∩ fixed G s b = D ∧ P.Cohesive G r K s b A (D ∩ P.holes G r K s b).card ∧
      exits G s b A A = n + (D ∩ P.holes G r K s b).card := by
  obtain ⟨t,d,y,I,T,j,rfl,rfl⟩ := a
  have z := sink_again sink d
  have h := sink _ d
  obtain ⟨p,q⟩ := sink_projection m sel z h
  have g : Base G (t b) (· ∈ T) := fun _ k => ⟨I,T,j,k,fun _ u => u⟩
  have eq : T ∩ fixed G t b ∩ P.holes G r K s b = T ∩ P.holes G r K s b := by
    rw [inter_assoc,inter_eq_right.mpr (show P.holes G r K s b ⊆ fixed G t b from
      (filter_subset ..).trans q.same.le)]
  rw [eq]
  exact ⟨_,q.shadow_fixed,q.cohesive m sel z h y g j.sub (witness_linked j),
    q.exits_shadow m sel z h y cur g j.sub⟩

#print axioms Recorded.unique
#print axioms Recorded.draw
end ThreeEdges.Support.Policy
