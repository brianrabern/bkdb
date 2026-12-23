import RedNine

/-! # When the second neighbour of x is in the new triangle, XV §6 -/

namespace BK9.V3.Slots.UnmarkedSide
open Finset SimpleGraph BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    {s t : A} {S T W U : Finset V} {P : Finset (Finset V)}
    {x z l u r v y a b : V} {X Z Y : N} {M : MovingFamily G F}
    (f : UnmarkedSide M s J S T x z l u r v X Z)
    (hl : l ∈ F.family.occupied s X) (two : F.family.occupancy X = 2)
    (e : LaterComparisons M) (occ : M.occurs t I W P)
    (d : LowTriangle I W U l b) (by' : b ∈ F.family.pool Y)
include f hl occ d by'

theorem far_node (uniq : M.PartnerUnique) : X ≠ Y ∧ b ≠ z := by
  have ln := F.family.within s X hl
  have pair : M.pair t l b := ⟨I,_,W,P,U,occ,d⟩
  constructor
  · rintro rfl
    exact (M.apart pair).2 (M.nodes.clique X ln by' d.ne)
  · rintro rfl
    exact f.frame.left.2.ne (uniq Z _ f.right s t x l f.turn.pair (M.reverse pair))

include e two

theorem enter (uniq : M.PartnerUnique) (tests : Reentry M)
    (ordinary : (F.site X).seven = false) (ut : u ∈ U) : False := by
  have xy := (f.far_node hl occ d by' uniq).1
  have w := (M.inputs f.occurs).witness
  have us := (mem_sdiff.mp f.frame.swap_left.left.1).1
  have uo := f.fixed hl two e.separate (show u ∈ ({u,r,v} : Finset V) by simp)
  have un : u ∉ (F.site X).carrier := by
    intro uc
    have mem : u ∈ F.family.occupied s X := by
      rw [M.carrier_full f.moving (by simp [ordinary,two])]
      exact mem_inter.mpr ⟨uc,w.sub us⟩
    exact uo X (F.family.within s X mem)
  have uy := tests.missing occ d ut by' ordinary (f.pair_pool hl two) f.frame.left.2.ne
    (w.edges f.frame.swap_left.left.2.symm) un
  obtain ⟨a,ao⟩ := MovingFamily.occupied_nonempty F s Y
  have ay := F.family.within s Y ao
  have ul : u ∈ lowPart J 4 S := f.swap_left.turn.right_low
  have fresh : a ∉ anchors J S u := by
    intro old
    obtain ⟨as',ua⟩ := mem_anchors.mp old
    have loc := f.row_contacts (a := u) (by simp) ua as'
    rw [mem_insert,mem_insert,mem_insert] at loc
    rcases loc with ex | ez | el | row
    · exact xy (Displays.pool_unique f.left (ex ▸ ay))
    · exact (f.frame.terminal.reverse_join w.critical).separate _
        f.frame.swap_left.left.1 f.frame.swap_left.left.2 (ez ▸ ua.symm)
    · exact xy (Displays.pool_unique (F.family.within s X hl) (el ▸ ay))
    · exact f.fixed hl two e.separate row Y ay
  have adj := f.all_clique u (by simp) l (by simp) f.frame.lu.symm
  have gain := tests.cyclic f.occurs occ d ut ul hl by' uy ao fresh adj
  have eq := MovingFamily.gain_contacts f.occurs ul gain (mem_inter.mp ao).2
    (e.member ao (w.sub us) uy uo) fresh
  apply tests.initiation f.occurs occ d ut ul hl by' uy ao gain eq adj
  intro c hc
  obtain ⟨cu,ct⟩ := mem_erase.mp hc
  obtain ⟨sub,fixed⟩ := M.pair_fixed occ d s
  have mem : c ∈ anchors G (F.H s) u := mem_anchors.mpr
    ⟨(mem_anchors.mp (sub ct)).1,(M.inputs occ).witness.edges (d.clique _ ut _ ct cu.symm)⟩
  rw [eq] at mem
  exact (mem_insert.mp mem).resolve_left (fun eq => fixed _ ct Y (eq.symm ▸ ay))

end BK9.V3.Slots.UnmarkedSide
