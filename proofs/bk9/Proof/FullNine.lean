import FixedContacts

/-! # The full node in the unmarked nine, XV §6 -/

namespace BK9.V3.Slots.UnmarkedSide
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s : A} {S T : Finset V} {x z l u r v y : V} {X Z n : N}
    {M : MovingFamily G F} (f : UnmarkedSide M s J S T x z l u r v X Z)
include f

theorem right_out : r ∉ F.family.pool X := by
  intro rx
  have eq := M.nodes.same f.turn.moving
    (show r ∈ F.family.occupied s X from mem_inter.mpr
      ⟨rx,(M.positions f.occurs).inside (mem_sdiff.mp f.frame.right.1).1⟩)
    ((M.inputs f.occurs).witness.edges f.frame.right.2)
  exact f.diff eq.symm

theorem left_occurs (pool : l ∈ F.family.pool X) : l ∈ F.family.occupied s X :=
  mem_inter.mpr ⟨pool,(M.positions f.occurs).inside (mem_sdiff.mp f.frame.left.1).1⟩

theorem full_mem (full : F.family.occupancy X = 3) : l ∈ F.family.occupied s X := by
  have eq := eq_of_subset_of_card_le f.candidates (by
    rw [F.family.size,full,card_eq_three.mpr ⟨_,_,_,f.frame.left.2.ne,
      f.frame.swap_left.left.2.ne,f.frame.lu,rfl⟩])
  rw [eq]
  simp

theorem right_low : r ∈ lowPart J 4 S := by
  obtain ⟨B,h⟩ := M.primary s
  have w := (M.inputs f.occurs).witness
  exact (f.frame.terminal.four_contacts w.critical f.frame.size
    (w.critical_cap h M.bound) f.frame.right.1).1

theorem full_hit (e : EndPlacement M) (full : F.family.occupancy X = 3) :
    r ∈ (F.site Z).carrier := by
  have w := (M.inputs f.occurs).witness
  have rz := (mem_sdiff.mp f.frame.left.1).2
  have uz := (mem_sdiff.mp f.frame.swap_left.left.1).2
  simp only [mem_insert,not_or] at rz uz
  have seven : (F.site X).seven = true := by
    rcases F.pool_sizes X with h | h
    · exact h.1
    · omega
  have sat := M.carrier_full f.moving (by simp [seven,full])
  have out : r ∉ (F.site X).carrier := by
    intro mem
    apply f.right_out
    apply F.family.within s X
    rw [sat]
    exact mem_inter.mpr ⟨mem,w.sub (mem_filter.mp f.right_low).1⟩
  have cap := e.cap f.occurs f.right_low f.frame.lu rz.2.1 uz.2.1
    (f.full_mem full) (f.swap_left.full_mem full) f.turn.occupied
    (f.frame.adjacent w.critical).symm (f.frame.swap_left.adjacent w.critical).symm f.frame.right.2.symm
  exact (cap.resolve_left out).resolve_left out

theorem other_seven (e : EndPlacement M) (full : F.family.occupancy X = 3) :
    (F.site Z).seven = true :=
  M.three_members f.turn.moving (f.full_hit e full) (f.swap_right.full_hit e full)
    ((M.positions f.occurs).inside (mem_filter.mp f.right_low).1)
    ((M.positions f.occurs).inside (mem_filter.mp f.swap_right.right_low).1)
    f.frame.right.2.ne f.frame.swap_right.right.2.ne f.frame.rs

theorem full_not_red (e : EndPlacement M) (full : F.family.occupancy X = 3)
    (uniq : M.PartnerUnique) : ¬ (M.displays uniq).red l := by
  intro red
  obtain ⟨t,I,inst,W,P,U,y,occ,d,label,_,sub,fixed⟩ := M.red_rows uniq red s
  have eq := e.full_contains f.moving (f.full_mem full) full d.size sub
    (Finset.disjoint_left.mpr (fun _ hu => fixed _ hu X))
  have w := (M.inputs f.occurs).witness
  have hit : r ∈ U := by
    rw [eq]
    exact mem_sdiff.mpr ⟨mem_anchors.mpr ⟨w.sub (mem_filter.mp f.right_low).1,
      w.edges (f.frame.adjacent w.critical)⟩,f.right_out⟩
  exact e.nonlarge occ label (mem_insert_of_mem hit) (f.other_seven e full) (f.full_hit e full)

variable [Fintype N] [DecidableEq N] {blocked : N → Finset V}

theorem no_full (e : EndPlacement M) (uniq : M.PartnerUnique)
    (sol : Matching.Solution F.family (M.displays uniq).matching blocked s)
    (full : F.family.occupancy X = 3) : False := by
  let D := M.displays uniq
  have one := f.other_one e.separate (f.full_mem full)
  have xp := D.member_of_partner f.left f.right (show D.partner x z from ⟨s,f.pair⟩)
  have regular := D.full_regular full xp (F.family.within s X (f.full_mem full))
    (F.family.within s X (f.swap_left.full_mem full))
    f.frame.left.2.ne f.frame.swap_left.left.2.ne f.frame.lu
    (D.strong_sub_red (f.full_not_red e full uniq))
    (D.strong_sub_red (f.swap_left.full_not_red e full uniq))
  have half := (D.pair_pressure sol f.left f.right f.pair (D.one_safe one)).2.resolve_left regular
  have eq := D.one_seven one (f.other_seven e full)
  rw [eq] at half
  contradiction

end BK9.V3.Slots.UnmarkedSide
