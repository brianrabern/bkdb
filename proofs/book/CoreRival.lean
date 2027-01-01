import CoreExclusion

/-! # An exchange only creates permanently incompatible cores -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

/-- The membership of a single vertex distinguishes every occurrence
of one core from every occurrence of the other. -/
def Opposed (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (D A : Finset V) (i : V) : Prop :=
  ∀ t, ReflTransGen (P.Move G r K b) s t →
    (CoreAt G t b D → i ∉ t b) ∧ (CoreAt G t b A → i ∈ t b)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (o : P.Offer G r K s b i W)
include m sel sink o

/-- No minimum and no assumption about the number of exits. -/
theorem Offer.revival (eq : W ∩ fixed G s b = D)
    (old : ¬ CoreAt G s b A) (a : CoreAt G (o.afterSwap i) b A) :
    ¬ Disjoint D A ∧ P.Opposed G r K s b D A i ∧
    ∃ n, P.Recorded G r K s b A n ∧ (n ≤ 3 → Introduces G s b o.high i) := by
  classical
  have path := ReflTransGen.single (o.choose_spare m sel o.spare)
  have same := fixed_eq m sel sink path
  have cat : P.InCatalogue G r K s b A := ⟨_,path,a⟩
  have hit : ¬ Disjoint A (P.holes G r K s b) :=
    fun clear => old ((catalogue_iff m sel sink .refl cat).mpr clear)
  refine ⟨eq ▸ o.revived_overlap m sel sink a hit,?_⟩
  obtain ⟨z,k,h⟩ := not_disjoint_iff.mp hit
  have zf := same.le (a.sub k)
  have out : z ∉ W := fun zw =>
    notMem_empty _ ((live_guard m sel sink o.ready.domain.cur o.j).2.le (mem_inter.mpr ⟨zw,h⟩))
  have no := Finset.disjoint_left.mp (a.clear m sel (sink_again sink path)) k
  obtain ⟨d,next⟩ := o.move_data m sel
  have zi : G.Adj z i := by
    by_contra miss
    have le := degree_plus_hole m sel sink path zf
    rw [ite_eq_left h,ite_eq_right no] at le
    have e := d.step_degree m z
    rw [ite_eq_right miss] at e
    unfold afterSwap at le
    omega
  constructor
  · intro t p
    exact ⟨o.away_when_live m sel sink p eq,fun b => by_contra fun away =>
      o.private_unseen m sel sink (mem_sdiff.mpr ⟨zf,out⟩) zi.symm p away (b.seen k)⟩
  obtain ⟨J,T,j,part,bad⟩ := a.realise
  have inside := release_closed m next j (mem_inter.mp (part.ge k)).1 (a.sub k)
    (d.enters m next).1 zi
  exact ⟨_,⟨_,path,next,J,T,j,part,rfl⟩,fun few =>
    ⟨T,mem_small.mpr ⟨j.sub,bad,few⟩,inside⟩⟩

/-- Choose a spare so every core that appears has at least four
intrinsic exits and is separated from the old core by this same spare. -/
theorem Offer.clean_swap (eq : W ∩ fixed G s b = D) :
    ∃ j ∈ o.pool, ∀ A, ¬ CoreAt G s b A → CoreAt G (o.afterSwap j) b A →
      ¬ Disjoint D A ∧ P.Opposed G r K s b D A j ∧
        ∃ n, P.Recorded G r K s b A n ∧ 4 ≤ n := by
  obtain ⟨j,l,safe⟩ := o.avoids_small m sel sink
  refine ⟨j,l,fun A old a => ?_⟩
  obtain ⟨meet,apart,n,recA,small⟩ := (o.sibling j l).revival m sel sink eq old a
  have h : ¬ n ≤ 3 := fun le => safe (small le)
  exact ⟨meet,apart,n,recA,by omega⟩

#print axioms Offer.revival
#print axioms Offer.clean_swap
end ThreeEdges.Support.Policy
