import LaterComparisons

/-! # A third low on a nonlarge protected label, XV §6 -/

namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s : A} {S T : Finset V} {x z l u r v y a b : V} {X Z n : N}
    {M : MovingFamily G F} (f : UnmarkedSide M s J S T x z l u r v X Z)
    (hl : l ∈ F.family.occupied s X) (two : F.family.occupancy X = 2)
    (e : LaterComparisons M)

namespace MovingFamily

omit [Fintype V] [DecidableRel J.Adj] in
theorem occupied_nonempty (F : Restriction A N V) (s : A) (n : N) : (F.family.occupied s n).Nonempty := by
  apply card_pos.mp
  rw [F.family.size]
  have := F.pool_sizes n
  omega

theorem gain_contacts {P : Finset (Finset V)} (occ : M.occurs s J S P) (hx : x ∈ lowPart J 4 S)
    (gain : GainFive G (F.H s) x) (yh : y ∈ F.H s) (xy : G.Adj x y) (new : y ∉ anchors J S x) :
    anchors G (F.H s) x = insert y (anchors J S x) := by
  obtain ⟨B,mn⟩ := M.primary s
  have w := (M.inputs occ).witness
  have sub := (w.anchors_le x).trans (filter_subset_filter _ w.sub)
  symm
  apply eq_of_subset_of_card_le (insert_subset (mem_anchors.mpr ⟨yh,xy⟩) sub)
  rw [card_insert_of_notMem new]
  have deg : (anchors J S x).card = 4 := (mem_filter.mp hx).2
  rw [deg]
  exact (mn.opposite (M.bound _) (w.sub (mem_filter.mp hx).1) gain).1.le

end MovingFamily

include f hl two e

theorem UnmarkedSide.not_red (uniq : M.PartnerUnique) : ¬ (M.displays uniq).red l := by
  intro red
  obtain ⟨t,I,inst,W,P,U,y,occ,d,label,_,_,_⟩ := M.red_rows uniq red s
  have eq := f.red_triangle hl two e.toEndPlacement occ d label
  obtain ⟨B,mn⟩ := M.primary s
  have w := (M.inputs f.occurs).witness
  apply e.label_gain (s := s) (U := U) occ label (subset_insert ..) d.size
  · intro a au
    exact w.sub (f.in_rows (mem_insert_of_mem (eq ▸ au))).1
  intro a au
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (U.erase a).card by
    rw [card_erase_of_mem au,d.size]; decide)
  obtain ⟨ba,bu⟩ := mem_erase.mp hb
  have ex := f.extra_red occ d label (eq ▸ au) au (eq ▸ bu) bu ba.symm
  exact (w.spare mn (M.bound _) (f.in_rows (mem_insert_of_mem (eq ▸ au))).1 ex).1

end BK9.V3.Slots
