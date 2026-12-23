import MissingNine

/-! # The unmarked nine is impossible at the common minimum, XV §6 -/

namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V] [DecidableEq N] [Fintype N]
    {F : Restriction A N V} {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s : A} {S T : Finset V} {x z l u r v : V} {X Z : N} {blocked : N → Finset V}
    {M : MovingFamily G F} (f : UnmarkedSide M s J S T x z l u r v X Z)
    (e : LaterComparisons M) (tests : Reentry M) (uniq : M.PartnerUnique)
    (sol : Matching.Solution F.family (M.displays uniq).matching blocked s)
include f e tests sol

theorem UnmarkedSide.no_left (hl : l ∈ F.family.occupied s X) : False := by
  let D := M.displays uniq
  have one := f.other_one e.separate hl
  have safe := D.one_safe one
  obtain ⟨exc,rule⟩ := D.pair_pressure sol f.left f.right f.pair safe
  have two : F.family.occupancy X = 2 := by
    have no : F.family.occupancy X ≠ 3 := f.no_full e.toEndPlacement uniq sol
    have too : F.family.occupancy X ≠ 1 := fun eq => D.one_safe eq exc
    have := F.pool_sizes X
    omega
  have xp := D.member_of_partner f.left f.right (show D.partner x z from ⟨s,f.pair⟩)
  obtain ⟨sz,ord,red | plain | ⟨large,member⟩⟩ :=
    D.two_exception two exc xp (F.family.within s X hl) f.frame.left.2.ne
  · exact f.not_red hl two e uniq red
  · exact f.not_plain hl two e.toEndPlacement plain
  have reg : ¬ (D.node X).special := by
    intro sp
    have le := (D.matching.degree_le X).trans ((D.node X).special_count sp)
    omega
  obtain ⟨b,⟨Y,by'⟩,t,I,inst,W,P,U,occ,d⟩ := D.endpoint_pair member
  by_cases ut : u ∈ U
  · exact f.enter hl two e occ d by' uniq tests ord ut
  have seven := f.missed hl two e occ d by' uniq ut
  have half := rule.resolve_left reg
  rw [D.one_seven one seven] at half
  contradiction

theorem UnmarkedSide.one : F.family.occupancy X = 1 := by
  have eq : F.family.occupied s X = {x} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr f.occupied)
    intro a ha
    have mem := f.candidates ha
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact mem_singleton_self _
    · exact (f.no_left e tests uniq sol ha).elim
    · exact (f.swap_left.no_left e tests uniq sol ha).elim
  rw [← F.family.size s,eq,card_singleton]

omit f in
theorem MovingFamily.no_unmarked (occ : M.occurs s J S ∅) (nine : S.card = 9) : False := by
  classical
  obtain ⟨B,mn⟩ := M.primary s
  have i := M.inputs occ
  have cap := i.witness.critical_cap mn M.bound
  have low := i.labels.low_split i.witness.critical i.ore cap
  obtain ⟨T,x,z,d⟩ := low.terminal_of_nine nine
  obtain ⟨l,u,r,v,fr⟩ := d.frame i.witness.critical cap nine
  obtain ⟨dx,dz⟩ := M.tips occ d
  obtain ⟨X,_,hx⟩ := i.moving ⟨dx,by simp⟩
  obtain ⟨Z,_,hz⟩ := i.moving ⟨dz,by simp⟩
  have f : UnmarkedSide M s J S T x z l u r v X Z := ⟨occ,fr,hx,hz⟩
  let D := M.displays uniq
  exact D.one_safe (f.one e tests uniq sol)
    (D.pair_pressure sol hx hz f.pair (D.one_safe (f.turn.one e tests uniq sol))).1

end BK9.V3.Slots
