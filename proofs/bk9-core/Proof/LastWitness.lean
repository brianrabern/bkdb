import NoUnmarked

/-! # The remaining marked thirteen at the same state and solution -/

namespace BK9.V3.Slots.MovingFamily
open Finset SimpleGraph HighLabels BK9.V3.Partition
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V] [DecidableEq N] [Fintype N]
    {F : Restriction A N V} {G J K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel K.Adj]
    {s : A} {blocked : N → Finset V} {S R : Finset V} {P : Finset (Finset V)}
    {t : V → Finset V} {m : V → V} (M : MovingFamily G F) (uniq : M.PartnerUnique)
    (sol : Matching.Solution F.family (M.displays uniq).matching blocked s)
    (occ : M.occurs s J S P) (p : ProtectedReduction J S P t m K R)
include sol occ p

theorem last_witness (small : SmallParents S P) (edge : DisplayEdges J S P m)
    (ban : NoCandidateLow F J S P) (later : LaterComparisons M) (tests : Reentry M) :
    S.card = 13 ∧ P.card = 1 ∧ R.card = 9 ∧
      ∃ i x z U, protectedSet J S P = {i} ∧ HighAt J S i ∧ insert i (t i) ∈ P ∧
        OffHigh J S P (m i) ∧ HighAt K R x ∧ J.Adj (m i) x ∧
        LowTriangle K R U x z ∧ Disjoint U (protectedSet J S P) := by
  obtain ⟨B,h⟩ := M.primary s
  obtain ⟨nine,(⟨none,size⟩ | ⟨one,size⟩),⟨U,x,z,d,clear⟩,all⟩ :=
    M.final_nine uniq sol occ p h.left small edge ban
  · have empty := card_eq_zero.mp none
    subst P
    exact (M.no_unmarked later tests uniq sol occ size).elim
  obtain ⟨i,eq⟩ := card_eq_one.mp (p.label_count.symm.trans one)
  have hi : i ∈ protectedSet J S P := by rw [eq]; simp
  obtain ⟨a,ha,e⟩ := all i hi
  refine ⟨size,one,nine,i,?_⟩
  rcases d.nine_high p.critical nine ha with rfl | rfl
  · exact ⟨_,_,U,eq,(mem_protected.mp hi).1,(p.label _ hi).1,p.mate_off hi,ha,e,d,clear⟩
  · exact ⟨_,_,U,eq,(mem_protected.mp hi).1,(p.label _ hi).1,p.mate_off hi,ha,e,d.swap,clear⟩

end BK9.V3.Slots.MovingFamily
