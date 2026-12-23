import CompleteCarrier

/-! # The small orders from an untouched minimum -/

namespace BK9.V3.Slots.Displays.WitnessPlacement
open Finset SimpleGraph HighLabels
open scoped Classical
variable {V N A : Type*} [DecidableEq V] [Fintype V] [DecidableEq N] [Fintype N]
    {G J K : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel K.Adj]
    {F : Restriction A N V} {D : Displays G F} {S R : Finset V}
    {P : Finset (Finset V)} {t : V → Finset V} {m : V → V} {s : A} {blocked : N → Finset V}
    (q : D.WitnessPlacement s J S P) (p : ProtectedReduction J S P t m K R)
    (sol : Matching.Solution F.family D.matching blocked s)
    (untouched : ∀ {T x y}, LowTriangle K R T x y → Disjoint T (protectedSet J S P))
include q p sol untouched

theorem reserved_of_untouched : ReservedOn K R D.exceptional := by
  have vis := q.visible p untouched
  exact ⟨D.terminal_slots sol p.critical p.cap vis,
    fun d => q.isolated p sol vis d,fun hu hv e => q.completion p hu hv e⟩

theorem small_of_untouched : R.card = 5 ∨ R.card = 9 :=
  p.small_orders (q.reserved_of_untouched p sol untouched)

end BK9.V3.Slots.Displays.WitnessPlacement
