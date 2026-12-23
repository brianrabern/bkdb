import MarkedFull

/-! # Payment on the marked thirteen, XV §§5.1–5.2 -/

namespace BK9.V3.Slots.MarkedSide
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V] [DecidableEq N] [Fintype N]
    {F : Restriction A N V} {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s : A} {S U T : Finset V} {P : Finset (Finset V)}
    {p y x z a b c : V} {X Z : N} {M : MovingFamily G F} {blocked : N → Finset V}
    (f : MarkedSide M s J S P U T p y x z a b c X Z)
    (uniq : M.PartnerUnique)
    (sol : Matching.Solution F.family (M.displays uniq).matching blocked s)
include f sol

theorem no_full (e : LaterComparisons M) (labels : FixedLabels M) :
    c ∉ F.family.pool X := by
  intro cx
  let D := M.displays uniq
  have af := f.a_fixed e.separate cx
  have bf := f.swap.a_fixed e.separate cx
  have one := f.z_one (af Z) (bf Z)
  have full := f.x_full cx
  obtain ⟨exc,drop⟩ := D.pair_pressure sol f.left.2 f.right.2 f.pair (D.one_safe one)
  have xp := D.member_of_partner f.left.2 f.right.2 (show D.partner x z from ⟨s,f.pair⟩)
  have not_strong : y ∉ (D.node X).strong := fun h =>
    f.not_strong e.separate cx uniq (mem_filter.mp h).2.2
  have nr := f.not_red e.toEndPlacement cx labels uniq
  have reg := D.full_regular full xp f.mate.2 cx f.shape.left.ne (f.xa_if_c cx).ne
    f.shape.yc.ne not_strong (D.strong_sub_red nr)
  have unused : y ∉ D.endpoints X := fun mem => (D.endpoint_free mem).2.1
    (mem_filter.mpr ⟨f.mate.2,f.red uniq⟩)
  have cm := D.full_forces full exc reg f.mate.2 cx f.shape.yc.ne unused
  obtain ⟨d,⟨k,dk⟩,t,I,inst,W,Q,R,occ,pair⟩ := D.endpoint_pair cm
  obtain ⟨out,ga⟩ := f.z_target e.toEndPlacement cx occ pair dk uniq
  have gb := (f.swap.z_target e.toEndPlacement cx occ pair dk uniq).2
  have w := (M.inputs f.occurs).witness
  obtain ⟨za,zb⟩ := f.shape.x_case (f.xa_if_c cx)
  have az := e.opposite_at ((F.fixed_H af s t).mp f.ah) af ga f.right.2 out (w.edges za.symm)
    (.terminal occ pair (f.a_in_new e.toEndPlacement cx occ pair) cx dk)
  have bz := e.opposite_at ((F.fixed_H bf s t).mp f.swap.ah) bf gb f.right.2 out (w.edges zb.symm)
    (.terminal occ pair (f.swap.a_in_new e.toEndPlacement cx occ pair) cx dk)
  have seven := M.three_members f.right az bz f.ah f.swap.ah za.ne zb.ne f.shape.ab
  have half := drop.resolve_left reg
  rw [D.one_seven one seven] at half
  contradiction

theorem x_safe (no : c ∉ F.family.pool X) : (M.displays uniq).matching.kind X ≠ .exceptional := by
  let D := M.displays uniq
  rw [ne_eq,← D.exceptional_iff (show x ∈ F.family.pool X from f.left.2)]
  apply D.red_extras sol f.left f.right f.pair
  intro i hi ix
  rw [f.x_pair no,mem_insert,mem_singleton] at hi
  rw [hi.resolve_left ix]
  exact ⟨f.mate.1,f.red uniq⟩

end BK9.V3.Slots.MarkedSide
