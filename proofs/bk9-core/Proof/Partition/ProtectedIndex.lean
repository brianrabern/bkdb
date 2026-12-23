import Partition.IndexBond

/-! # A353 v2 VII §3. Both protected cases lock the actual changing index -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q r : Position V} {D I A K R : Finset V}
  {l k : Lift V} {x y i z : V}

theorem Protected.bond (a : Protected G l.state.flip i x R) (m : Reverse.Minimum G)
    (g : Good G l.state) (eq : l.rows I = anchors G l.state.B x)
    (only : Sole G R y) (one : Sole G (l.rows I) x) :
    Bond G l I i (insert x (l.rows I)) (insert y R) := by
  obtain ⟨w,lab⟩ := a.labelled
  have old := g.right.label _ _ _ lab
  have node : FourIndex G l I := by
    refine ⟨by rw [eq]; exact filter_subset _ _,?_⟩
    rw [eq]
    exact a.high.four m g.primary.flip
  have yi : y ∈ l.rows I := by rw [eq]; exact a.opposite g.flip only.1
  have key : insert x (l.rows I) ∪ insert y R = l.rows I ∪ R := by
    apply Subset.antisymm
    · exact union_subset (insert_subset (mem_union_right _ a.xr) subset_union_left)
        (insert_subset (mem_union_left _ yi) subset_union_right)
    exact union_subset_union (subset_insert _ _) (subset_insert _ _)
  refine ⟨node,node.four.insert one.1,(old.four.insert only.1).isClique,?_,
    one.support_eq,R,w,lab,only.support_eq⟩
  rw [key,card_union_of_disjoint (g.primary.disj.mono node.sub old.sub),
    node.four.card_eq,old.four.card_eq]

theorem CaseTwo.bond (c : CaseTwo G l.state.flip i x y z R) (m : Reverse.Minimum G)
    (g : Good G l.state) (eq : l.rows I = anchors G l.state.B x) :
    Bond G l I i (insert x (l.rows I)) (insert z (insert y R)) := by
  have a := c.triangle m g.flip
  have sup := c.double.supports m
  obtain ⟨w,lab⟩ := c.active.labelled
  refine ⟨⟨by rw [eq]; exact filter_subset _ _,by rw [eq]; exact c.double.left⟩,
    by rw [eq]; exact a.five,a.six.isClique,?_,by rw [eq]; exact sup.1,R,w,lab,sup.2⟩
  rw [eq]
  have n := card_union_add_card_inter (insert x (anchors G l.state.flip.H x))
    (insert z (insert y R))
  rw [a.five.card_eq,a.six.card_eq,a.three] at n
  change (insert x (anchors G l.state.flip.H x) ∪ insert z (insert y R)).card = 8
  omega

theorem Wide.bond (a : Wide G p l.state x y r) (m : Reverse.Minimum G)
    (eq : l.rows I = anchors G l.state.B x) (on : ¬ Off l.state.right x) :
    ∃ i A K, Bond G l I i A K := by
  have g := (a.source.stable m).toGood
  cases a.use with
  | ordinary d => exact (on d.off).elim
  | large c xx => exact (on ((c.large xx).off m g.right)).elim
  | paired active only one => exact ⟨_,_,_,active.bond m g eq only (by rw [eq]; exact one)⟩
  | two c => exact ⟨_,_,_,c.bond m g eq⟩

theorem Stage.free_use (g : Stage G p D l) (m : Reverse.Minimum G)
    (eq : l.rows I = anchors G l.state.B x) (off : Off l.state.right x)
    (walk : ReflTransGen (Transit G p D) l k)
    (a : Wide G p k.state y z r) (key : k.rows I = anchors G k.state.B y) :
    Off k.state.right y := by
  by_contra on
  obtain ⟨j,A,K,b⟩ := a.bond m key on
  have old := b.reached m (g.reached m walk) (g.terminal _ walk)
  obtain ⟨Q,w,lab,_⟩ := old.right
  exact off _ _ _ lab (old.representative (g.tied.stable m).toGood lab
    (by rw [eq]; exact fun _ h => (mem_anchors.mp h).2))

end BK9.V3.Partition
