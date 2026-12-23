import Partition.JointRules

/-! # A353 v2 VIII §§1,3. Counted trees and all indexed fours on B
are transported by the actual transposition used in the lift. -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q r : Position V} {D I A : Finset V} {l k : Lift V} {x y u v : V}

theorem Wide.edge_swap (w : Wide G p q x y r) (m : Reverse.Minimum G)
    (hu : u ∈ q.B) (hv : v ∈ q.B) :
    G.Adj (Equiv.swap y x u) (Equiv.swap y x v) ↔ G.Adj u v := by
  have e := Histories.wide m p w
  have ux : u ≠ x := fun h => e.out (h ▸ hu)
  have vx : v ≠ x := fun h => e.out (h ▸ hv)
  by_cases uy : u = y
  · subst u
    by_cases vy : v = y
    · simp [vy]
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne vy vx]
    exact ⟨fun h => ((e.adjacent m hv vy).mp h.symm).symm,
      fun h => ((e.adjacent m hv vy).mpr h.symm).symm⟩
  rw [Equiv.swap_apply_of_ne_of_ne uy ux]
  by_cases vy : v = y
  · rw [vy,Equiv.swap_apply_left]
    exact e.adjacent m hu uy
  rw [Equiv.swap_apply_of_ne_of_ne vy vx]

theorem Wide.tree (w : Wide G p q x y r) (m : Reverse.Minimum G)
    (tree : Tree G A) (sub : A ⊆ q.B) : Tree G (A.image (Equiv.swap y x)) := by
  induction tree with
  | @node Q four extendsFive =>
    have out : x ∉ Q := fun h => (Histories.wide m p w).out (sub h)
    by_cases hit : y ∈ Q
    · have eq := w.four_eq m sub four (not_disjoint_iff.mpr ⟨_,hit,(w.effect m).hit⟩)
      have five : G.IsNClique 5 (insert x Q) := four.insert fun _ h =>
        (mem_anchors.mp (eq ▸ h)).2
      rw [image_swap_present out hit]
      exact .node (five.erase_of_mem (mem_insert_of_mem hit)) ⟨_,five,erase_subset _ _⟩
    rw [image_swap_absent out hit]
    exact .node four extendsFive
  | @join Q T a b _ _ bridge left right =>
    rw [image_union]
    have qsub := subset_union_left.trans sub
    have tsub := subset_union_right.trans sub
    refine .join (left qsub) (right tsub)
      ⟨?_,mem_image_of_mem _ bridge.left,mem_image_of_mem _ bridge.right,
        (w.edge_swap m (qsub bridge.left) (tsub bridge.right)).mpr bridge.adj,?_⟩
    · apply disjoint_left.mpr
      intro v hv ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      obtain ⟨z,hz,key⟩ := mem_image.mp ht
      exact disjoint_left.mp bridge.disj hu ((Equiv.swap y x).injective key ▸ hz)
    intro u hu v hv edge
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    obtain ⟨rfl,rfl⟩ := bridge.only _ hc _ hd ((w.edge_swap m (qsub hc) (tsub hd)).mp edge)
    exact ⟨rfl,rfl⟩

theorem Wide.counted (w : Wide G p q x y r) (m : Reverse.Minimum G)
    (count : A ∈ Partition.counted G q.B) : A.image (Equiv.swap y x) ∈ Partition.counted G r.B := by
  have e := Histories.wide m p w
  obtain ⟨sub,tree,cl⟩ := mem_counted.mp count
  rw [w.left,← image_swap_present e.out e.mem]
  refine mem_counted.mpr ⟨image_subset_image sub,w.tree m tree sub,?_⟩
  intro u hu v hv edge
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
  exact mem_image_of_mem _ (cl _ hc _ hd ((w.edge_swap m (sub hc) hd).mp edge))

theorem CountedFour.walk (h : CountedFour G l.state.B (l.rows I)) (m : Reverse.Minimum G)
    (path : ReflTransGen (Transit G p D) l k) : CountedFour G k.state.B (k.rows I) := by
  induction path with
  | refl => exact h
  | tail _ step ih =>
    obtain ⟨x,y,a,eq⟩ := step
    obtain ⟨A,count,sub⟩ := ih
    rw [Lift.rows_change eq]
    exact ⟨_,(a.wide m).counted m count,image_subset_image sub⟩

end BK9.V3.Partition
