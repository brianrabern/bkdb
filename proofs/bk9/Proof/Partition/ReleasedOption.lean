import Partition.OptionPermission

/-! # A353 v2 VI §3. A released occupant becomes an option, and has no exit -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q r : Position V} {R : Finset V}

theorem Ordinary.released (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (yr : y ∈ R) (step : Restricted G p q r) (left : r.B = (insert x q.B).erase y)
    (right : r.H = q.H) (lab : r.left i = some ((insert x R).erase y,y)) :
    Ordinary G r i y ((insert x R).erase y) := by
  have g := step.source.stable m
  have yb := (a.record g.toGood).sub yr
  have yq : y ∈ insert x R := mem_insert_of_mem yr
  have eq : insert y r.B = insert x q.B := by rw [left,insert_erase (mem_insert_of_mem yb)]
  refine ⟨⟨by rw [left]; exact notMem_erase _ _,?_⟩,⟨y,lab⟩,?_,?_⟩
  · rw [right]; exact disjoint_left.mp g.primary.disj yb
  · rw [eq,insert_erase yq]
    exact a.unique
  rw [eq,left,(g.primary.ordinary_exchange a.hole a.unique a.small yq).1]
  exact a.small

theorem Ordinary.option_of_release (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (c : Chosen G p q) (yr : y ∈ R) (yd : y ∈ assigned G p)
    (keep : covered G p q.B ⊆ covered G p ((insert x q.B).erase y))
    (ok : Permitted G (insert x R) y) : OptionAt G p q y := by
  obtain ⟨r,step,left,right,lab⟩ := a.restricted m c.toBest yr yd ok keep
  exact ⟨r,.single step,i,_,a.released m yr step left right lab⟩

theorem Ordinary.no_exit (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (c : Chosen G p q) (yr : y ∈ R) (o : OptionAt G p q y) :
    degIn G (q.B \ R) y = 0 := by
  obtain ⟨r,step,left,right,lab⟩ := a.option_release m c yr o
  have eq := ((a.released m yr step left right lab).degrees m step.target).1
  rw [left] at eq
  have row := ((c.stable m).primary.four_exits m.degree_le a.hole
    (a.degrees m c.toBest).1).2
  rw [a.contacts m c.toBest] at row
  have count := (row y yr).2
  omega

theorem OptionAt.reached (o : OptionAt G p q x) (c : Chosen G p q)
    (walk : ReflTransGen (Restricted G p) q r) : OptionAt G p r x := by
  obtain ⟨s,up,data⟩ := o
  exact ⟨s,(c.terminal _ walk).trans up,data⟩

theorem OptionAt.before (o : OptionAt G p r x)
    (walk : ReflTransGen (Restricted G p) q r) : OptionAt G p q x := by
  obtain ⟨s,up,data⟩ := o
  exact ⟨s,walk.trans up,data⟩

end BK9.V3.Partition
