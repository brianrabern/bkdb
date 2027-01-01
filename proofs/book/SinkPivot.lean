import SinkTrim
import CoreExclusion

/-! # Every retained fixed vertex can be the sole blank -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj] {c : V → ℕ}

/-- No position works on D. Each vertex has its own position
where a single deletion works for the entire slice. -/
structure PivotSet (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (D : Finset V) : Prop
    extends P.Trim G r K s b D where
  pos : D.Nonempty
  bad : ∀ t, ReflTransGen (P.Move G r K b) s t → ¬ ColOn G (slice G t b D) 4
  pivot : ∀ z ∈ D, ∃ t, ReflTransGen (P.Move G r K b) s t ∧
    ∃ c, FourOn G (slice G t b (D.erase z)) c

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (cur : (P.chosen G r).current K s)
include m sel sink cur

theorem pivot_set (bad : ∀ t, ReflTransGen (P.Move G r K b) s t → ¬ ColOn G (t b) 4) :
    ∃ D, P.PivotSet G r K s b D := by
  let L := (fixed G s b).powerset.filter fun A =>
    ∀ t, ReflTransGen (P.Move G r K b) s t → ¬ ColOn G (slice G t b A) 4
  have full : fixed G s b ∈ L := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,fun t path => ?_⟩
    rw [slice,← fixed_eq m sel sink path,sdiff_union_of_subset (show fixed G t b ⊆ t b from filter_subset ..)]
    exact bad t path
  obtain ⟨D,k,small⟩ := exists_min_image L card ⟨_,full⟩
  obtain ⟨df,no⟩ := mem_filter.mp k
  have sub := mem_powerset.mp df
  have paint (z) (h : z ∈ D) : ∃ t, ReflTransGen (P.Move G r K b) s t ∧
      ∃ c, FourOn G (slice G t b (D.erase z)) c := by
    by_contra! miss
    exact (card_lt_card (erase_ssubset h)).not_ge (small _
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans sub),
        fun t p ⟨c,a,l⟩ => miss t p c ⟨a,l⟩⟩))
  have core (t) (p : ReflTransGen (P.Move G r K b) s t) :
      ∃ A ⊆ D, CoreAt G t b A :=
    core_inside (sub.trans (fixed_eq m sel sink p).ge) (no t p)
  refine ⟨D,⟨⟨sub,?_⟩,?_,no,paint⟩⟩
  · intro z h
    obtain ⟨t,p,c,g⟩ := paint z h
    obtain ⟨A,l,a⟩ := core t p
    obtain ⟨J,W,j,eq,_⟩ := a.realise
    have za : z ∈ A := by
      by_contra off
      have inc : A ⊆ D.erase z := fun v hv =>
        mem_erase.mpr ⟨fun e => off (e ▸ hv),l hv⟩
      exact a.bad (colOn_of_subgraph (G := G) (S := slice G t b (D.erase z))
        ⟨c,g.bound,g.valid⟩ (union_subset_union Subset.rfl inc) (fun _ _ _ _ e => e))
    exact ⟨t,p,J,W,j,eq.le.trans l,(mem_inter.mp (eq.ge za)).1⟩
  obtain ⟨A,l,a⟩ := core s .refl
  obtain ⟨J,W,j,eq,_⟩ := a.realise
  obtain ⟨v,k⟩ := j.critical.crit.nonempty
  by_cases f : Release G (s b) v
  · obtain ⟨y,h,_⟩ := touches_fixed m sel cur j k f
    exact ⟨_,l (eq.le h)⟩
  exact ⟨v,l (eq.le (mem_inter.mpr ⟨k,mem_filter.mpr ⟨j.sub k,f⟩⟩))⟩

#print axioms pivot_set
end ThreeEdges.Support.Policy
