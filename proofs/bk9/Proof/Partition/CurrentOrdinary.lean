import Partition.DeclarationIndex

/-! # A353 v2 VII §3. The unique current ordinary representative and its options -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D I : Finset V} {l k : Lift V} {x y : V}

structure OrdinaryRow (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (l : Lift V) (I : Finset V) (y : V) : Prop where
  rows : actualRows G p D l I = insert y (l.rows I)
  own : y ∈ l.state.H \ D
  off : Off l.state.right y
  small : ¬ Large G y
  choice : OptionAt G p l.state y
  only : Sole G (l.rows I) y

theorem current_ordinary (m : Reverse.Minimum G) (g : Stage G p D l)
    (path : ReflTransGen (Transit G p D) l k) (a : Histories.OrdinaryUse G D k I x)
    (unc : ¬ CountedFour G l.state.B (l.rows I)) : ∃ y, OrdinaryRow G p D l I y := by
  have t := g.reached m path
  have f := (a.site m t path).index m g
  obtain ⟨supp,eq⟩ := ordinary_support m g path a unc
  have key : support G (l.rows I) = (actualRows G p D l I : Set V) := by rw [eq,supp]
  have five : G.IsNClique 5 (actualRows G p D l I) := by
    rw [eq,a.row]
    exact (a.high_full.four m (t.tied.stable m).primary.flip).insert fun _ h =>
      (mem_anchors.mp h).2
  obtain ⟨y,mem,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (l.rows I).card < (actualRows G p D l I).card by
      rw [f.four.card_eq,five.card_eq]; decide)
  have rows := (eq_of_subset_of_card_le
    (insert_subset mem (actualRows_in .refl I)) (by
      rw [five.card_eq,card_insert_of_notMem out,f.four.card_eq])).symm
  have own := (g.tied.filled y).resolve_left fun h => out (g.occupant m f mem h)
  have sm : ¬ Large G y := fun h => a.small (h.five m five mem (by rw [eq]; simp))
  have back := g.terminal _ path
  have yk : y ∈ actualRows G p D k I := g.actualRows_eq path I ▸ mem
  obtain ⟨clean,off,opt⟩ := t.representative m (f.walk m path).1 a.row a.off back yk own
  refine ⟨y,rows,mem_sdiff.mpr ⟨own,clean⟩,off,sm,opt sm,(f.support m mem).resolve_left out,?_⟩
  intro u full
  have ua : u ∈ support G (l.rows I) := .inr full
  rw [key,rows] at ua
  exact (mem_insert.mp ua).resolve_right full.outside

theorem current_two (m : Reverse.Minimum G) (g : Stage G p D l)
    (path : ReflTransGen (Transit G p D) l k) (a : Histories.OrdinaryUse G D k I x)
    (unc : ¬ CountedFour G l.state.B (l.rows I)) :
    2 ≤ (l.rows I ∩ options G p l.state).card := by
  have t := g.reached m path
  obtain ⟨y,now⟩ := current_ordinary m g path a unc
  have eq := now.rows.symm.trans (ordinary_support m g path a unc).2
  have same := congrArg (fun A => A ∩ options G p l.state) eq
  have xo := mem_options.mpr ((a.depart m t).option m t.tied.toBest)
  have yo := mem_options.mpr now.choice
  have out : x ∉ k.rows I := by rw [a.row]; simp
  change insert y (l.rows I) ∩ options G p l.state =
    insert x (k.rows I) ∩ options G p l.state at same
  rw [insert_inter_of_mem yo,g.tied.toChosen.options_eq (transit_restricted m path),
    insert_inter_of_mem xo] at same
  have n := congrArg Finset.card same
  rw [card_insert_of_notMem (fun h => now.only.1.outside (mem_inter.mp h).1),
    card_insert_of_notMem (fun h => out (mem_inter.mp h).1)] at n
  rw [g.tied.toChosen.options_eq (transit_restricted m path)]
  have := a.many m t
  omega

end BK9.V3.Partition
