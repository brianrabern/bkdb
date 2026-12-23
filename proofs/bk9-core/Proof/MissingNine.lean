import EnterNine

/-! # When the second neighbour of x is absent from the new triangle -/

namespace BK9.V3.Slots.UnmarkedSide
open Finset SimpleGraph BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    {s t : A} {S T W U : Finset V} {P : Finset (Finset V)}
    {x z l u r v c a b : V} {X Z Y : N} {M : MovingFamily G F}
    (f : UnmarkedSide M s J S T x z l u r v X Z)
    (hl : l ∈ F.family.occupied s X) (two : F.family.occupancy X = 2)
    (e : LaterComparisons M)
include f hl two e

omit [DecidableRel I.Adj] in
theorem only_z (fresh : WitnessExtraContact G (F.H s) J S r c)
    (off : ∀ n, c ∉ F.family.pool n) (xy : X ≠ Y)
    (ay : a ∈ F.family.pool Y) (ah : a ∈ F.H s) (ra : G.Adj r a) : a = z := by
  have w := (M.inputs f.occurs).witness
  obtain ⟨B,mn⟩ := M.primary s
  have eq := (w.spare mn (M.bound _) (mem_filter.mp f.right_low).1 fresh).2
  have hit : a ∈ anchors G (F.H s) r := mem_anchors.mpr ⟨ah,ra⟩
  rw [eq] at hit
  obtain ⟨as',e'⟩ := mem_anchors.mp ((mem_insert.mp hit).resolve_left (fun eq => off Y (eq ▸ ay)))
  have row := f.row_contacts (a := r) (by simp) e' as'
  rw [mem_insert,mem_insert,mem_insert] at row
  rcases row with ex | ez | el | row
  · exact (xy (Displays.pool_unique f.left (ex ▸ ay))).elim
  · exact ez
  · exact (xy (Displays.pool_unique (F.family.within s X hl) (el ▸ ay))).elim
  · exact (f.fixed hl two e.separate row Y ay).elim

variable (occ : M.occurs t I W P) (d : LowTriangle I W U l b) (by' : b ∈ F.family.pool Y)
include occ d by'

theorem missed (uniq : M.PartnerUnique) (miss : u ∉ U) : (F.site Z).seven = true := by
  obtain ⟨xy,bz⟩ := f.far_node hl occ d by' uniq
  obtain ⟨c,out,eq⟩ := f.if_missing hl two e.toEndPlacement occ d miss
  obtain ⟨sub,fixed⟩ := M.pair_fixed occ d s
  have ru : r ∈ U := by rw [eq]; simp
  have vu : v ∈ U := by rw [eq]; simp
  have cu : c ∈ U := by rw [eq]; simp
  have rc := f.extra_row occ d (by simp) ru (by simp) vu f.frame.rs cu out
  have vc := f.extra_row occ d (by simp) vu (by simp) ru f.frame.rs.symm cu out
  have g := (M.inputs occ).witness
  have rb := g.edges (d.second _ ru).symm
  have bb : b ∉ F.H s := fun bh => bz (f.only_z hl two e rc (fixed _ cu) xy by' bh rb)
  have w := (M.inputs f.occurs).witness
  obtain ⟨B,mn⟩ := M.primary s
  have rh := (mem_anchors.mp (sub ru)).1
  have vh := (mem_anchors.mp (sub vu)).1
  have ry := e.opposite_at rh (fixed _ ru)
    (w.spare mn (M.bound _) (mem_filter.mp f.right_low).1 rc).1 by' bb rb
    (.terminal occ d ru (F.family.within s X hl) by')
  have vy := e.opposite_at vh (fixed _ vu)
    (w.spare mn (M.bound _) (mem_filter.mp f.swap_right.right_low).1 vc).1 by' bb
    (g.edges (d.second _ vu).symm) (.terminal occ d vu (F.family.within s X hl) by')
  obtain ⟨a,ao⟩ := MovingFamily.occupied_nonempty F s Y
  have ay := F.family.within s Y ao
  have az := f.only_z hl two e rc (fixed _ cu) xy ay (mem_inter.mp ao).2
    (e.member ao rh ry (fixed _ ru))
  have yz := Displays.pool_unique (show z ∈ F.family.pool Y from az ▸ ay) f.right
  subst Y
  exact M.three_members f.turn.moving ry vy rh vh f.frame.right.2.ne
    f.frame.swap_right.right.2.ne f.frame.rs

end BK9.V3.Slots.UnmarkedSide
