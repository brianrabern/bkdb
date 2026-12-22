import BorodinKostochka

/-! Spell out the targets in Mathlib, independently of the definition of BK9.Statement. -/

example : BK9.Statement := BK9.borodin_kostochka_nine

example (V : Type) [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (hd : ∀ v, _root_.SimpleGraph.degree G v ≤ 9) (hk : _root_.SimpleGraph.CliqueFree G 9) :
    _root_.SimpleGraph.Colorable G 8 :=
  BK9.borodin_kostochka_nine V G hd hk

example {V : Type*} [Finite V] (G : _root_.SimpleGraph V)
    (hd : ∀ v, (G.neighborSet v).ncard ≤ 9) (hk : _root_.SimpleGraph.CliqueFree G 9) :
    _root_.SimpleGraph.Colorable G 8 :=
  BK9.borodin_kostochka_nine_finite G hd hk

example {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree = 9) (hχ : 9 ≤ G.chromaticNumber) :
    ∃ s, _root_.SimpleGraph.IsNClique G 9 s :=
  BK9.nine_clique_of_chromaticNumber G hd.le hχ

-- Key intermediate results, including the five inputs to the final contradiction.
#print axioms BK9.V3.Tips.one_missing
#print axioms BK9.V3.Tips.Display.partial_contacts
#print axioms BK9.V3.CriticalOn.non_ore_bound
#print axioms BK9.V3.CriticalOn.ore_iff
#print axioms BK9.V3.Partition.filled_exists
#print axioms BK9.V3.Histories.compulsory_maximum
#print axioms BK9.V3.Partition.joint_exists
#print axioms BK9.V3.Static.impossible
#print axioms BK9.V3.Partition.Joint.all_witnesses
#print axioms BK9.V3.Slots.MovingFamily.exists_small
#print axioms BK9.V3.ProtectedReduction.order_bound
#print axioms BK9.V3.Partition.MovingSystem.exists_of_minimum
#print axioms BK9.V3.Partition.MovingSystem.later_comparisons
#print axioms BK9.V3.Partition.MovingSystem.label_tests
#print axioms BK9.V3.Partition.MovingSystem.reentry
#print axioms BK9.V3.Partition.MovingSystem.display_inputs
#print axioms BK9.V3.Partition.MovingSystem.partner_unique
#print axioms BK9.V3.Slots.MovingFamily.impossible

#print axioms BK9.no_order_minimum
#print axioms BK9.borodin_kostochka_nine
#print axioms BK9.borodin_kostochka_nine_finite
#print axioms BK9.nine_clique_of_chromaticNumber
