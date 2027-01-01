import SinkPivot

/-! # One colouring of the releases tests every witness -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj] {c : V → ℕ}

noncomputable def leftAt (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (c : V → ℕ) (v : V) := range 4 \ (anchors G R v).image c

/-- The list obstruction depends only on a fixed component and the
colours on its release boundary. No witness is specified. -/
structure Refuses (G : SimpleGraph V) [DecidableRel G.Adj] (R D : Finset V)
    (c : V → ℕ) (C : Finset V) : Prop where
  comp : Component G D C
  fail : ¬ ListCol G C (leftAt G R c)

omit [Fintype V] in
theorem colour_parts (dis : Disjoint R A) (paint : FourOn G R c)
    (ok : ∀ C, Component G A C → ListCol G C (leftAt G R c)) :
    ColOn G (R ∪ A) 4 := by
  have eq : (R ∪ A) \ A = R := by
    ext v
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨.inl h,disjoint_left.mp dis h⟩⟩
  have fin : ListCol G A (residual G (R ∪ A) A c) := by
    unfold BK9.V3.residual GallaiForest.left
    rw [eq]
    exact list_components ok
  obtain ⟨d,b,e⟩ := glue (fun v h => mem_range.mpr (paint.bound v (eq.le h)))
    (fun v h u k => paint.valid v (eq.le h) u (eq.le k)) fin
  exact ⟨d,fun v h => mem_range.mp (b v h),e⟩

omit [Fintype V] in
theorem Refuses.tight (a : Refuses G R D c C) (dis : Disjoint R D)
    (cap : ∀ v ∈ C, degIn G (R ∪ D) v ≤ 4) :
    ∀ v ∈ C, degIn G (R ∪ D) v = 4 ∧
      Set.InjOn c ↑(anchors G R v) ∧ degIn G C v = (leftAt G R c v).card := by
  have info (v) (k : v ∈ C) :
      degIn G C v ≤ (leftAt G R c v).card ∧
      degIn G (R ∪ D) v = (anchors G R v).card + degIn G C v ∧
      4 ≤ (leftAt G R c v).card + ((anchors G R v).image c).card := by
    have eq := degIn_union (G := G) dis v
    rw [← a.comp.degree k] at eq
    have l := le_card_sdiff ((anchors G R v).image c) (range 4)
    rw [card_range] at l
    have b := cap v k
    have e : ((anchors G R v).image c).card ≤ degIn G R v := card_image_le
    unfold leftAt
    exact ⟨by omega,eq,by omega⟩
  intro v k
  obtain ⟨ge,eq,l⟩ := info v k
  have f := le_of_not_gt (fun lt => a.fail
    (listCol_of_surplus a.comp.conn (fun u h => (info u h).1) k lt))
  have b := cap v k
  have e : ((anchors G R v).image c).card ≤ (anchors G R v).card := card_image_le
  exact ⟨by omega,card_image_iff.mp (by omega),le_antisymm ge f⟩

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (cur : (P.chosen G r).current K s) (h : P.Trim G r K s b D)
include m sel sink cur h

/-- For the same colours, every critical witness in the slice contains
an entire refusing component of D. -/
theorem Trim.hits (paint : FourOn G (releaseSetAt G s b) c)
    (j : Witness G (s b) J W) (inside : W ∩ fixed G s b ⊆ D) :
    ∃ C ⊆ W, Refuses G (releaseSetAt G s b) D c C := by
  let R := releaseSetAt G s b
  have inc : W ⊆ R ∪ (W ∩ D) := by
    intro v k
    by_cases f : v ∈ fixed G s b
    · exact mem_union_right _ (mem_inter.mpr ⟨k,inside (mem_inter.mpr ⟨k,f⟩)⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨j.sub k,f⟩)
  by_contra! no
  apply j.critical.bad
  refine colOn_of_subgraph (colour_parts
    (show Disjoint R (W ∩ D) from disjoint_sdiff.symm.mono_right (inter_subset_right.trans h.sub))
    paint ?_) inc (fun _ _ _ _ e => j.edges e)
  intro C a
  by_contra fail
  apply no C (a.sub.trans inter_subset_left)
  refine ⟨⟨a.sub.trans inter_subset_right,a.nonempty,a.conn,?_⟩,fail⟩
  intro v k z l e
  obtain ⟨vw,vd⟩ := mem_inter.mp (a.sub k)
  exact a.closed v k z (mem_inter.mpr
    ⟨h.closed m sel sink cur j vw (h.sub vd) (mem_union_right _ l) e,l⟩) e

theorem Trim.rainbow (a : Refuses G (releaseSetAt G s b) D c C) (v) (k : v ∈ C) :
    v ∉ P.holes G r K s b ∧ Set.InjOn c ↑(anchors G (releaseSetAt G s b) v) ∧
    degIn G C v = (leftAt G (releaseSetAt G s b) c v).card := by
  have eq (u) (l : u ∈ C) := h.degree m sel sink cur (a.comp.sub l)
  obtain ⟨full,rain⟩ := a.tight (disjoint_sdiff.symm.mono_right h.sub)
    (fun u l => (Nat.le_add_right ..).trans (eq u l).le) v k
  refine ⟨fun hole => ?_,rain⟩
  have e := eq v k
  rw [ite_eq_left hole] at e
  change degIn G (slice G s b D) v = 4 at full
  omega

#print axioms Trim.hits
#print axioms Trim.rainbow
end ThreeEdges.Support.Policy
