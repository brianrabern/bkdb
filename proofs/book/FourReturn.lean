import FixedFour
import MatchingCut

/-! # Every reappearance of the four restores the high and the two-cut -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {x w y z u : V} {D U B T : Finset V} {K : Holds V}
    {F : SimpleGraph V} [DecidableRel F.Adj]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
    (fix : B ⊆ fixed G t b) (size : B.card = 4) (cl : CliqueOn G B)
include m cur f fix size cl

theorem fixed_four_cut (sub : B ⊆ T) : crossing F (T \ B) B = 4 := by
  classical
  have one (i) (ib : i ∈ B) : degIn F (T \ B) i = 1 := by
    obtain ⟨lo,eq⟩ := fixed_low m cur.1.1.1 f (sub ib) (fix ib)
    have adj : anchors F B i = B.erase i := by
      refine Subset.antisymm (anchors_subset_erase ..) ?_
      intro j hj
      obtain ⟨ne,jb⟩ := mem_erase.mp hj
      exact mem_anchors.mpr ⟨jb,(mem_anchors.mp (eq.ge
        (mem_anchors.mpr ⟨sub jb,cl _ ib _ jb ne.symm⟩))).2⟩
    have three : degIn F B i = 3 := by
      change (anchors F B i).card = 3
      rw [adj,card_erase_of_mem ib,size]
    have h := degIn_union (G := F) (v := i) (show Disjoint B (T \ B) from disjoint_sdiff)
    rw [union_sdiff_of_subset sub,lo,three] at h
    omega
  unfold crossing
  rw [sum_congr rfl one]
  simp [size]

include sel
theorem Domain.four_return (a : P.Domain G r K b D U s)
    (path : ReflTransGen (P.Move G r K b) s t) (many : 1 < (U ∩ s b).card)
    (wu : w ∈ U) (two : degIn G B w = 2) (hit : ¬ Disjoint B T) :
    B ⊆ T ∧ HighAt F T w ∧ Split F (T \ insert w B) B w ∧
      crossing F (T \ insert w B) B = 2 := by
  classical
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (anchors G B w).card from by
    change 0 < degIn G B w; omega)
  have sub := four_closed m cur f fix size cl hit
  have wt := a.four_stays m cur f sel path many wu fix size cl hit
    (mem_anchors.mp hz).1 (mem_anchors.mp hz).2
  have rw := (a.along m sel path).release _ wu (f.sub wt)
  have out : w ∉ B := fun k => (mem_filter.mp (fix k)).2 rw
  have same : anchors F B w = anchors G B w := by
    ext i
    rw [mem_anchors,mem_anchors]
    refine ⟨fun h => ⟨h.1,f.edges h.2⟩,fun h => ⟨h.1,?_⟩⟩
    have eq := (fixed_low m cur.1.1.1 f (sub h.1) (fix h.1)).2
    exact (mem_anchors.mp (eq.ge (mem_anchors.mpr ⟨wt,h.2.symm⟩))).2.symm
  have fw : degIn F B w = 2 := by unfold degIn; rw [same]; exact two
  let A := T \ insert w B
  have wa : w ∉ A := by simp [A]
  have cov : T.erase w = A ∪ B := by
    ext i
    have := fun h : i ∈ B => sub h
    simp only [A,mem_union,mem_sdiff,mem_insert,mem_erase]
    grind
  have sep : Disjoint A B := (disjoint_sdiff.mono_left (subset_insert ..)).symm
  have left : A.Nonempty := by
    have n := f.large (cur.1.1.1 b).1.left
    have k := card_union_of_disjoint sep
    rw [← cov,card_erase_of_mem wt,size] at k
    exact card_pos.mp (by omega)
  have right : B.Nonempty := ⟨z,(mem_anchors.mp hz).1⟩
  have cut := fixed_four_cut m cur f fix size cl sub
  have eq : T \ B = insert w A := by
    ext i
    simp only [A,mem_sdiff,mem_insert]
    grind
  rw [eq,crossing_comm] at cut
  unfold crossing at cut
  rw [sum_insert wa,fw,← crossing,crossing_comm] at cut
  have n : crossing F A B = 2 := by omega
  obtain ⟨hi,k⟩ := TwoExits.rigid f.critical cov wt sep left right n (capJ m cur f w wt)
  refine ⟨sub,⟨wt,hi⟩,k.resolve_right ?_,n⟩
  intro bad
  have := bad.three
  omega

#print axioms Domain.four_return
end ThreeEdges.Support.Policy
