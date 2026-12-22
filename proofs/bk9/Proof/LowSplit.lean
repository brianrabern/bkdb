import LabelDescent
import CriticalDensity

/-! # Critical 5-Ore graphs obtained by splitting low vertices -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V]

/-- Construction by successive splits of degree-four vertices. In the
`split` constructor, `d.degrees` shows that the identified vertex is low
and its four former neighbours divide two and two at the tips. -/
inductive LowSplitOn : SimpleGraph V → Finset V → Prop
  | five {G S} (size : S.card = 5) (cl : CliqueOn G S) : LowSplitOn G S
  | split {G S T x y} [DecidableRel G.Adj]
      (d : LowTriangle G S T x y) (crit : CriticalOn G S)
      (cap : ∀ v ∈ S, degIn G S v ≤ 5)
      (child : LowSplitOn (LowTriangle.reduced G S T x y)
        (insert x (LowTriangle.rest S T x y))) : LowSplitOn G S

variable {G : SimpleGraph V} {S T : Finset V} {x y : V}
theorem LowSplitOn.ore (l : LowSplitOn G S) : FiveOreOn G S := by
  induction l with
  | five size cl => exact .five size cl
  | split d h _ _ ih => exact d.reverse_ore h ih

variable [Finite V] [DecidableRel G.Adj]

theorem LowTriangle.ore_reduce (d : LowTriangle G S T x y) (h : CriticalOn G S) (ore : FiveOreOn G S) :
    FiveOreOn (LowTriangle.reduced G S T x y) (insert x (LowTriangle.rest S T x y)) := by
  classical
  apply (d.critical h).ore_iff.mpr
  exact (d.potential_preserved h).symm.trans ore.potential_five

theorem FiveOreOn.low_split {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (ore : FiveOreOn G S) (h : CriticalOn G S)
    (cap : ∀ v ∈ S, degIn G S v ≤ 5) (cov : SquareCovered G S) : LowSplitOn G S := by
  classical
  rcases ore.has_terminal cap cov with ⟨sz,cl⟩ | ⟨T,x,y,d,_,_⟩
  · exact .five sz cl
  · exact .split d h cap ((d.ore_reduce h ore).low_split (d.critical h)
      (d.cap h cap) (d.covered_reduce h cap cov))
termination_by S.card
decreasing_by
  have := d.size_reduction h
  omega

theorem HighLabels.low_split {P : Finset (Finset V)} (lab : HighLabels G S P)
    (h : CriticalOn G S) (ore : FiveOreOn G S) (cap : ∀ v ∈ S, degIn G S v ≤ 5) :
    LowSplitOn G S := ore.low_split h cap lab.covered

/-- Any choice of terminal can be reduced. Retain exactly the disjoint
protected labels for the next step. -/
theorem HighLabels.any_terminal {P : Finset (Finset V)} (lab : HighLabels G S P)
    (h : CriticalOn G S) (ore : FiveOreOn G S) (cap : ∀ v ∈ S, degIn G S v ≤ 5)
    (d : LowTriangle G S T x y) [DecidableRel (LowTriangle.reduced G S T x y).Adj] :
    let K := LowTriangle.reduced G S T x y
    let R := insert x (LowTriangle.rest S T x y)
    CriticalOn K R ∧ (∀ v ∈ R, degIn K R v ≤ 5) ∧
    HighLabels K R (HighLabels.retained P S T x y) ∧ LowSplitOn K R :=
  ⟨d.critical h,d.cap h cap,lab.reduce d h cap,
    (d.ore_reduce h ore).low_split (d.critical h) (d.cap h cap) (d.covered_reduce h cap lab.covered)⟩

end BK9.V3
