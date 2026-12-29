import BlankTrial
import HoleReset

/-! # Move one blank inside the union of its witnesses -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {Y U : Finset V} {x : V}

open scoped Classical
omit [DecidableRel G.Adj] in
/-- Deleting one vertex succeeds precisely when it hits every witness. -/
theorem places_seen {v : V} (h : v ∈ places G (U.filter (Seen G U))) :
    v ∈ places G U := by
  classical
  refine mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,?_⟩
  by_contra bad
  obtain ⟨W,sub,J,le,crit,_⟩ := exists_criticalOn bad
  have j : Witness G U J W := ⟨sub.trans (erase_subset ..),le,crit⟩
  have all : W ⊆ U.filter (Seen G U) :=
    fun z k => mem_filter.mpr ⟨j.sub k,J,W,j,k⟩
  exact (notMem_erase v U (sub (places_sub crit.bad le all h))).elim

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (p : P.BestPaint G r K s b Y) (blank : x ∈ s b \ Y)
include m sel p blank

/-- We may place the blank so every side neighbour belongs to some
witness avoiding all other blanks. Different neighbours may need
different witnesses. -/
theorem BestPaint.cover :
    ∃ v ∈ insert x Y, Release G (s b) v ∧
      P.BestPaint G r K s b ((insert x Y).erase v) ∧
      ∀ z ∈ s b, G.Adj v z → Seen G (insert x Y) z := by
  classical
  let U := insert x Y
  let D := U.filter (Seen G U)
  have us : U ⊆ s b := insert_subset (mem_sdiff.mp blank).1 p.sub
  have du : D ⊆ U := filter_subset ..
  obtain ⟨W,sub,J,le,crit,_⟩ := exists_criticalOn (p.original blank)
  have j : Witness G (s b) J W := ⟨sub.trans us,le,crit⟩
  have inside : W ⊆ D := fun z h =>
    mem_filter.mpr ⟨sub h,J,W,⟨sub,le,crit⟩,h⟩
  have place : x ∈ places G U := mem_filter.mpr ⟨mem_insert_self ..,by
    simpa [U,(mem_sdiff.mp blank).2] using p.paint⟩
  have start : x ∈ places G D := mem_filter.mpr
    ⟨inside (places_sub crit.bad le sub place),
      colOn_of_subgraph (mem_filter.mp place).2 (erase_subset_erase _ du) (by simp)⟩
  obtain ⟨v,hv,rel,five⟩ : ∃ v ∈ places G D, Release G (s b) v ∧ 5 ≤ degIn G D v := by
    rcases high_or_four m sel p.cur j inside (du.trans us) start with
      ⟨v,h,k⟩ | ⟨Q,q,n,_,_,z,zh,a⟩
    · exact ⟨v,h,⟨j.sub k.1,(j.saturated (p.cur.1.1.1 b).1 (m.degree_le _) k.1 k.2.ge).1⟩,
        k.2.ge.trans ((card_le_card (j.anchors_le v)).trans (degIn_mono inside _))⟩
    obtain ⟨v,h⟩ := card_pos.mp (show 0 < (Q.erase z).card by
      rw [card_erase_of_mem zh,n]; decide)
    exact ⟨v,q (mem_of_mem_erase h),(a v h).1,(a v h).2.2.ge⟩
  have loc := places_seen hv
  refine ⟨v,(mem_filter.mp loc).1,rel,(p.transfer blank loc rel).2,?_⟩
  have all : anchors G D v = anchors G (s b) v :=
    eq_of_subset_of_card_le (filter_subset_filter _ (du.trans us))
      (((p.cur.1.1.1 b).1.opposite (m.degree_le _) rel.1 rel.2).1.le.trans five)
  intro z zs e
  exact (mem_filter.mp (mem_anchors.mp (all.ge (mem_anchors.mpr ⟨zs,e⟩))).1).2

#print axioms BestPaint.cover
end ThreeEdges.Support.Policy
