import FamilyMinimum

/-! # The low four in a nine and the clique of marks, XV §5 -/

namespace BK9.V3
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {J K : SimpleGraph V}
    [dec : DecidableRel K.Adj] {R T : Finset V} {h j x u : V}

theorem LowSplitOn.terminal_of_nine (l : LowSplitOn K R) (size : R.card = 9) :
    ∃ T h j, LowTriangle K R T h j := by
  cases l with
  | five n _ => omega
  | @split G S T x y inst d _ _ _ =>
    have eq : inst = dec := Subsingleton.elim _ _
    subst inst
    exact ⟨T,x,y,d⟩

namespace LowTriangle
variable (d : LowTriangle K R T h j) (w : CriticalOn K R) (size : R.card = 9)
include d w size

theorem low_four :
    (rest R T h j).card = 4 ∧ CliqueOn K (rest R T h j) ∧
      ∀ x ∈ rest R T h j, (K.Adj h x ∧ ¬K.Adj j x) ∨ (K.Adj j x ∧ ¬K.Adj h x) := by
  classical
  have join := d.reverse_join w
  have child := d.critical w
  have small := d.size_reduction w
  have cl := child.five_clique (by omega)
  refine ⟨by rw [card_insert_of_notMem join.x_out] at small; omega,?_,?_⟩
  · exact fun _ ha _ hb ne => (join.interior _ ha _ hb).mp
      (cl _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb) ne)
  · intro v hv
    have ne : h ≠ v := fun eq => join.x_out (eq.symm ▸ hv)
    have e := cl _ (mem_insert_self ..) _ (mem_insert_of_mem hv) ne
    rcases (join.split _ hv).mp e with e | e
    · exact .inl ⟨e,join.separate _ hv e⟩
    · exact .inr ⟨e,fun f => join.separate _ hv f e⟩

theorem four_contacts (cap : ∀ v ∈ R, degIn K R v ≤ 5) (hu : u ∈ rest R T h j) :
    u ∈ lowPart K 4 R ∧ ∃ v, HighAt K R v ∧ K.Adj v u := by
  classical
  have low : u ∈ lowPart K 4 R := by
    have eq := (d.reverse_join w).deg_split_interior hu
    have lt := degIn_card (G := reduced K R T h j) (show u ∈ insert h (rest R T h j) from mem_insert_of_mem hu)
    have := d.size_reduction w
    have us := (mem_sdiff.mp hu).1
    have := w.min_degree us
    exact mem_filter.mpr ⟨us,by omega⟩
  obtain ⟨dh,dj⟩ := d.tip_high w cap
  refine ⟨low,?_⟩
  rcases (d.low_four w size).2.2 u hu with e | e
  · exact ⟨h,dh,e.1⟩
  · exact ⟨j,dj,e.1⟩

end LowTriangle

namespace ProtectedReduction
variable [DecidableRel J.Adj] {S : Finset V} {P : Finset (Finset V)}
    {t : V → Finset V} {m : V → V} (p : ProtectedReduction J S P t m K R)
include p

theorem marks_in_four (d : LowTriangle K R T h j)
    (clear : Disjoint T (protectedSet J S P)) :
    protectedSet J S P ⊆ LowTriangle.rest R T h j := by
  intro v hv
  obtain ⟨dh,dj⟩ := p.tips d
  apply mem_sdiff.mpr
  refine ⟨p.marks hv,?_⟩
  simp only [mem_insert,not_or]
  exact ⟨fun eq => (p.high_iff.mp dh).2.1 (eq ▸ hv),
    fun eq => (p.high_iff.mp dj).2.1 (eq ▸ hv),Finset.disjoint_right.mp clear hv⟩

theorem mark_clique (size : R.card = 5 ∨ R.card = 9)
    (clear : ∀ {U x y}, LowTriangle K R U x y → Disjoint U (protectedSet J S P)) :
    CliqueOn K (protectedSet J S P) := by
  rcases size with five | nine
  · exact fun _ hu _ hv ne => p.critical.five_clique five _ (p.marks hu) _ (p.marks hv) ne
  obtain ⟨T,h,j,d⟩ := p.split.terminal_of_nine nine
  have sub := p.marks_in_four d (clear d)
  exact fun _ hu _ hv ne => (d.low_four p.critical nine).2.1 _ (sub hu) _ (sub hv) ne

end ProtectedReduction
end BK9.V3
