import NineCandidates

/-! # At most one mark remains on the nine, XV §5 -/

namespace BK9.V3
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {J K : SimpleGraph V}
    [DecidableRel J.Adj] [DecidableRel K.Adj] {S R T : Finset V} {P : Finset (Finset V)}
    {t : V → Finset V} {m : V → V} {x y i a : V}
    (p : ProtectedReduction J S P t m K R)
    (size : R.card = 9) (d : LowTriangle K R T x y) (clear : Disjoint T (protectedSet J S P))

include p size d clear in
theorem ProtectedReduction.moving_takes_only (hi : i ∈ protectedSet J S P)
    (ha : HighAt K R a) (ma : J.Adj (m i) a) :
    ∀ b, HighAt K R b → ¬ J.Adj i b := by
  intro b hb ib
  have il := p.marks_in_four d clear hi
  have ia := (p.lifts.edge _ (p.marks hi) _ ha.1).mpr ⟨_,_,.inr ⟨hi,rfl⟩,.inl rfl,ma⟩
  have ib' := (p.lifts.edge _ (p.marks hi) _ hb.1).mpr ⟨_,_,.inl rfl,.inl rfl,ib⟩
  have eq : a = b := by
    have join := d.reverse_join p.critical
    rcases d.nine_high p.critical size ha with rfl | rfl <;>
      rcases d.nine_high p.critical size hb with rfl | rfl
    · rfl
    · exact (join.separate _ il ia.symm ib'.symm).elim
    · exact (join.separate _ il ib'.symm ia.symm).elim
    · rfl
  subst b
  exact (p.family.terminal _ hi).ne (p.lifts.unique _ (p.marks hi) _ ha.1 _ _ _ _
    (.inl rfl) (.inl rfl) ib (.inr ⟨hi,rfl⟩) (.inl rfl) ma).1

namespace Slots.Displays.WitnessPlacement
open scoped Classical
variable {N A : Type*} [Fintype V] [Fintype N] [DecidableEq N]
    {G : SimpleGraph V} {F : Restriction A N V} {D : Displays G F}
    {s : A} {blocked : N → Finset V} (q : D.WitnessPlacement s J S P)
    (ban : NoCandidateLow F J S P) (edge : DisplayEdges J S P m)
    (sol : Matching.Solution F.family D.matching blocked s) (vis : D.Visible s K R)
include q p size d clear ban edge sol vis

theorem at_most_one : (protectedSet J S P).card ≤ 1 := by
  have cl : CliqueOn K (protectedSet J S P) :=
    fun _ hi _ hj ne => (d.low_four p.critical size).2.1 _
      (p.marks_in_four d clear hi) _ (p.marks_in_four d clear hj) ne
  have no {i j} (hi : i ∈ protectedSet J S P) (hj : j ∈ protectedSet J S P) : ¬ Arrow J m i j :=
    q.no_arrow_nine p size d clear ban hj sol vis edge hi
  have isolated {i} (hi : i ∈ protectedSet J S P) : ∀ b, HighAt J S b → ¬ J.Adj i b := by
    obtain ⟨a,ha,ma⟩ := q.moving_contact p size d clear ban hi sol vis
    exact p.protected_isolated edge hi (no hi) (p.moving_takes_only size d clear hi ha ma)
  apply card_le_one.mpr
  intro u hu v hv
  by_contra ne
  have link := ((p.mark_link edge cl hu hv ne).resolve_left (no hu hv)).resolve_left (no hv hu)
  exact edge.isolated hu hv link (isolated hu) (isolated hv)

end Slots.Displays.WitnessPlacement
end BK9.V3
