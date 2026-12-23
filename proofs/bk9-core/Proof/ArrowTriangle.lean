import SmallTests

/-! # A clique containing a mixed edge, XV §5 -/

namespace BK9.V3.ProtectedReduction
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {J K : SimpleGraph V}
    [DecidableRel J.Adj] [DecidableRel K.Adj]
    {S R : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}
    {x y z a u v : V} (p : ProtectedReduction J S P t m K R)
    (edge : DisplayEdges J S P m) (cl : CliqueOn K (protectedSet J S P))
    (lone : LoneHighContact J S P)
include p

theorem mate_off (hx : x ∈ protectedSet J S P) : OffHigh J S P (m x) :=
  (p.label _ hx).2

theorem not_loop (hx : x ∈ protectedSet J S P) : ¬ Arrow J m x x :=
  (p.family.terminal _ hx).missing

include edge cl

theorem mark_link (hx : x ∈ protectedSet J S P) (hy : y ∈ protectedSet J S P) (ne : x ≠ y) :
    Arrow J m x y ∨ Arrow J m y x ∨ J.Adj (m x) (m y) := by
  obtain ⟨a,b,xa,yb,e⟩ := (p.lifts.edge _ (p.marks hx) _ (p.marks hy)).mp (cl _ hx _ hy ne)
  rcases xa with rfl | ⟨_,rfl⟩ <;> rcases yb with rfl | ⟨_,rfl⟩
  · exact (edge.protected_apart hx hy e).elim
  · exact .inl e
  · exact .inr (.inl e.symm)
  · exact .inr (.inr e)

omit cl in
theorem arrow_locked (hx : x ∈ protectedSet J S P) (hy : y ∈ protectedSet J S P)
    (xy : Arrow J m x y) (off : OffHigh J S P a) : ¬ J.Adj (m y) a := by
  intro adj
  have eq := edge.mixed hx hy xy a off.1 adj
  exact off.2 _ (p.label _ hx).1 (eq.symm ▸ mem_insert_self ..)

theorem next_arrow (hx : x ∈ protectedSet J S P) (hy : y ∈ protectedSet J S P)
    (hz : z ∈ protectedSet J S P) (xy : Arrow J m x y) (xz : x ≠ z) (yz : y ≠ z) :
    Arrow J m y z := by
  rcases p.mark_link edge cl hy hz yz with e | e | e
  · exact e
  · exact (xz (edge.mixed hx hy xy _ (mem_protected.mp hz).1 (show J.Adj z (m y) from e).symm).symm).elim
  · exact (p.arrow_locked edge hx hy xy (p.mate_off hz) e).elim

include lone

theorem directed_triangle (hx : x ∈ protectedSet J S P) (hy : y ∈ protectedSet J S P)
    (hz : z ∈ protectedSet J S P) (xy : Arrow J m x y) (xz : x ≠ z) (yz : y ≠ z) :
    Arrow J m y z ∧ Arrow J m z x ∧ protectedSet J S P = {x,y,z} := by
  have ne : x ≠ y := fun eq => p.not_loop hx (eq.symm ▸ xy)
  have a := p.next_arrow edge cl hx hy hz xy xz yz
  have b := p.next_arrow edge cl hy hz hx a ne.symm xz.symm
  refine ⟨a,b,Subset.antisymm ?_ (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))⟩
  intro i hi
  simp only [mem_insert,mem_singleton]
  by_cases ix : i = x
  · exact .inl ix
  by_cases iy : i = y
  · exact .inr (.inl iy)
  have yi := p.next_arrow edge cl hx hy hi xy (Ne.symm ix) (Ne.symm iy)
  have eq := lone _ hy _ _ (p.mate_off hi).1 (p.mate_off hi).2 (p.mate_off hz).1 yi a
  exact .inr (.inr (p.family.mates_injective hi hz eq))

end BK9.V3.ProtectedReduction
