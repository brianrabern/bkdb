import PartnerUnique
import FramesInputs
import Partition.ActualLabelTests

/-! # Borodin–Kostochka at maximum degree nine

The restricted family, its matching, and the comparisons all use the same
joint reference. No edge tie is required in the minimum counterexample.
-/

namespace BK9

theorem no_order_minimum {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (m : Reverse.Minimum G) : False := by
  obtain ⟨A⟩ := V3.Partition.MovingSystem.exists_of_minimum m
  exact A.family.impossible A.later_comparisons A.label_tests A.reentry
    A.display_inputs A.partner_unique

/-- A finite graph of maximum degree at most nine with no nine-clique is
eight-colourable. The target is the original project definition. -/
theorem borodin_kostochka_nine : BK9.Statement := by
  by_contra h
  obtain ⟨V,ft,eq,G,d,g⟩ := exists_mule h
  exact no_order_minimum (Reverse.minimum_of_mule g)

end BK9
