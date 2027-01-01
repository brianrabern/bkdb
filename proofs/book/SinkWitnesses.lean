import SinkTransfer

/-! # One reference colouring for a whole family of witnesses -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj] {c : V → ℕ}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (cur : (P.chosen G r).current K s)
include m sel sink cur

/-- The reference position and colouring are chosen before any target
or witness. In particular the same transfer tests every witness at t. -/
theorem common_paint (h : P.Trim G r K s b D) (col : FourOn G (slice G s b (D \ B)) c)
    (path : ReflTransGen (P.Move G r K b) s t) :
    ∃ p d, Carried G s t b c d p ∧
      ∀ J W, Witness G (t b) J W → W ∩ fixed G t b ⊆ D →
      ∃ C ⊆ W, Refuses G (releaseSetAt G t b) D d C ∧
        (∀ v ∈ C, v ∉ P.holes G r K t b ∧ Set.InjOn d ↑(anchors G (releaseSetAt G t b) v) ∧
          degIn G C v = (leftAt G (releaseSetAt G t b) d v).card) ∧
        (¬ Disjoint C B ∨ ∃ v ∈ C, v ∈ P.holes G r K s b ∧
          ∃ x ∈ releaseSetAt G s b, x ∉ t b ∧ p x ∉ s b ∧
            ¬ G.Adj v x ∧ G.Adj v (p x) ∧ c v = c x) := by
  obtain ⟨p,d,a⟩ := carry m sel sink path (c := c)
    ⟨fun _ k => col.bound _ (mem_union_left _ k),
     fun _ k _ l => col.valid _ (mem_union_left _ k) _ (mem_union_left _ l)⟩
  have ht := h.along (fixed_eq m sel sink path) (sink _ path)
  have now := (lift_path cur path).choose
  have st := sink_again sink path
  refine ⟨p,d,a,fun J W j inside => ?_⟩
  obtain ⟨C,sub,rej⟩ := ht.hits m sel st now a.paint j inside
  refine ⟨C,sub,rej,ht.rainbow m sel st now rej,or_iff_not_imp_left.mpr fun off => ?_⟩
  exact a.conflict m sel sink path col h.sub rej (not_not.mp off) (fun v k => ⟨J,W,j,sub k⟩)

/-- Every witness on the trimmed side contains the blank at the
reference position and all of its fixed component. -/
theorem Trim.pinned (h : P.Trim G r K s b D)
    (col : FourOn G (slice G s b (D.erase z)) c)
    (j : Witness G (s b) J W) (inside : W ∩ fixed G s b ⊆ D)
    (comp : Component G D C) (zc : z ∈ C) :
    C ⊆ W ∧ ∀ v ∈ C, anchors G (slice G s b D) v ⊆ W := by
  have zw : z ∈ W := by
    by_contra off
    apply j.critical.bad
    refine colOn_of_subgraph (G := G) (S := slice G s b (D.erase z))
      ⟨c,col.bound,col.valid⟩ ?_ (fun _ _ _ _ e => j.edges e)
    intro v k
    by_cases f : v ∈ fixed G s b
    · exact mem_union_right _ (mem_erase.mpr
        ⟨fun e => off (e ▸ k),inside (mem_inter.mpr ⟨k,f⟩)⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨j.sub k,f⟩)
  have walk (v) (p : Reach G C z v) : v ∈ C ∧ v ∈ W := by
    induction p with
    | refl => exact ⟨zc,zw⟩
    | tail _ e ih => exact ⟨e.2,h.closed m sel sink cur j ih.2 (h.sub (comp.sub ih.1))
        (mem_union_right _ (comp.sub e.2)) e.1⟩
  have cw : C ⊆ W := fun v k => (walk v (comp.conn _ zc _ k)).2
  exact ⟨cw,fun v k _ l => h.closed m sel sink cur j (cw k) (h.sub (comp.sub k))
    (mem_anchors.mp l).1 (mem_anchors.mp l).2⟩

omit m sel sink cur in
/-- An exact reduction. It suffices to colour the releases so that
no whole component of the trimmed set refuses. -/
theorem Trim.extension (h : P.Trim G r K s b D) :
    ColOn G (slice G s b D) 4 ↔ ∃ d, FourOn G (releaseSetAt G s b) d ∧
      ∀ C, ¬ Refuses G (releaseSetAt G s b) D d C := by
  constructor
  · rintro ⟨d,a,e⟩
    refine ⟨d,⟨fun _ k => a _ (mem_union_left _ k),
      fun _ k _ l => e _ (mem_union_left _ k) _ (mem_union_left _ l)⟩,fun C f => ?_⟩
    have sub (x) (k : x ∈ C) : x ∈ slice G s b D := mem_union_right _ (f.comp.sub k)
    refine f.fail ⟨d,fun v k => mem_sdiff.mpr ⟨mem_range.mpr (a _ (sub _ k)),?_⟩,
      fun _ k _ l => e _ (sub _ k) _ (sub _ l)⟩
    intro w
    obtain ⟨u,g,eq⟩ := mem_image.mp w
    exact e _ (sub _ k) _ (mem_union_left _ (mem_anchors.mp g).1) (mem_anchors.mp g).2 eq.symm
  rintro ⟨d,a,no⟩
  exact colour_parts (disjoint_sdiff.symm.mono_right h.sub) a
    (fun C k => by_contra fun fail => no C ⟨k,fail⟩)

#print axioms common_paint
#print axioms Trim.pinned
#print axioms Trim.extension
end ThreeEdges.Support.Policy
