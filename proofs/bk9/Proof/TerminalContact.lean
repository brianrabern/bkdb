import PartnerKinds

/-! # XIII §1. Contacts of fixed rows from a second moving terminal -/
namespace BK9.V3.Slots.MovingTerminal
open Finset SimpleGraph HighLabels BK9.V3.Partition
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    {s t : A} {S T W U : Finset V} {P Q : Finset (Finset V)}
    {x y z u w c : V} {X Y Z : N} {M : MovingFamily G F}
    (d : MovingTerminal M s J S P T x y X Y)
    (e : MovingTerminal M t I W Q U x z X Z)
include d

section Basic
omit [DecidableRel I.Adj]

theorem swap : MovingTerminal M s J S P T y x Y X :=
  ⟨d.occurs,d.triangle.swap,d.right,d.left⟩

theorem pair : M.pair s x y := ⟨J,_,S,P,T,d.occurs,d.triangle⟩

theorem diff : X ≠ Y := by
  rintro rfl
  exact (M.apart d.pair).2 (M.nodes.clique X d.left d.right d.triangle.ne)

theorem high : F.family.high s X x :=
  ⟨(M.tip d.left d.pair).1,d.left⟩

theorem occupied : x ∈ F.family.occupied s X := F.family.high_mem _ _ _ d.high

theorem outside (ut : u ∈ T) : ∀ n, u ∉ F.family.pool n :=
  (M.pair_fixed d.occurs d.triangle s).2 _ ut

theorem fixed (ut : u ∈ T) (r) : u ∈ F.H r :=
  (mem_anchors.mp ((M.pair_fixed d.occurs d.triangle r).1 ut)).1

theorem adjacent (ut : u ∈ T) : G.Adj u x :=
  (M.inputs d.occurs).witness.edges (d.triangle.first _ ut).symm

theorem record (ut : u ∈ T) (hit : w ∈ anchors J S u) : w = x ∨ w = y ∨ w ∈ T := by
  rw [d.triangle.neighbors ut] at hit
  simpa only [mem_insert] using (mem_erase.mp hit).2

end Basic

include e

theorem other_row (cu : c ∈ U) : c ∈ S := by
  have hit := (M.pair_fixed e.occurs e.triangle s).1 cu
  rw [← M.high_contacts d.occurs (M.tips d.occurs d.triangle).1] at hit
  exact (mem_anchors.mp hit).1

theorem extra_row (ut : u ∈ T) (uu : u ∈ U) (cu : c ∈ U) (ct : c ∉ T) :
    WitnessExtraContact G (F.H s) J S u c := by
  refine ⟨e.fixed cu s,(M.inputs e.occurs).witness.edges
    (e.triangle.clique _ uu _ cu (fun eq => ct (eq ▸ ut))),?_,.inl (d.other_row e cu)⟩
  intro hit
  rcases d.record ut hit with h | h | h
  · exact e.outside cu X (h.symm ▸ d.left)
  · exact e.outside cu Y (h.symm ▸ d.right)
  exact ct h

theorem row_gain (ut : u ∈ T) (uu : u ∈ U) (cu : c ∈ U) (ct : c ∉ T) :
    GainFive G (F.H s) u ∧ anchors G (F.H s) u = insert c (anchors J S u) := by
  obtain ⟨B,mn⟩ := M.primary s
  exact (M.inputs d.occurs).witness.spare mn (M.bound u)
    (mem_filter.mp (d.triangle.low ut)).1 (d.extra_row e ut uu cu ct)

end BK9.V3.Slots.MovingTerminal
