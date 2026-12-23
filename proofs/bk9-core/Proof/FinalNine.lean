import OneMark

/-! # The two remaining parent orders at the common minimum, XV §5 -/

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

theorem final_nine (free : Free G (F.H s)) (small : SmallParents S P)
    (edge : DisplayEdges J S P m) (ban : NoCandidateLow F J S P) :
    R.card = 9 ∧ ((P.card = 0 ∧ S.card = 9) ∨ (P.card = 1 ∧ S.card = 13)) ∧
    (∃ T h j, LowTriangle K R T h j ∧ Disjoint T (protectedSet J S P)) ∧
    ∀ i ∈ protectedSet J S P, ∃ a, HighAt K R a ∧ J.Adj (m i) a := by
  obtain ⟨B,minimum⟩ := M.primary s
  have q := M.placement uniq occ
  have seen := M.recorded uniq occ p
  have w := (M.inputs occ).witness
  have clear : ∀ {T x y}, LowTriangle K R T x y → Disjoint T (protectedSet J S P) :=
    fun d => q.untouched p sol seen w minimum M.bound M.nodes.seven d
  have nine := (q.small_of_untouched p sol clear).resolve_left
    (p.exclude_five edge q.lone small (w.large free))
  obtain ⟨T,x,y,d⟩ := p.split.terminal_of_nine nine
  have vis := q.visible p clear
  have le := q.at_most_one p nine d (clear d) ban edge sol vis
  rw [← p.label_count] at le
  have := p.size_labels
  exact ⟨nine,by omega,⟨T,x,y,d,clear d⟩,
    fun _ hi => q.moving_contact p nine d (clear d) ban hi sol vis⟩

end BK9.V3.Slots.MovingFamily
