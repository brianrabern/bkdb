import Separation

/-! # A direct exchange needs only the five-clique test -/

namespace ThreeEdges.Support
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s : Sides V} {b : Bool} {x w : V}

def Complete (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) :=
  ∀ b, Primary G (s b) (s (!b)) ∧ Filled (s b) (s (!b))

theorem Complete.full (h : Complete G s) (b : Bool) :
    Disjoint (s b) (s (!b)) ∧ ∀ v, v ∈ s b ∨ v ∈ s (!b) :=
  ⟨(h b).1.disj,(h b).2⟩

/-- A candidate in the support works precisely when it creates no
five-clique. No separate cost inequality or optimality test is required. -/
theorem Complete.swap_iff (h : Complete G s) (degree : ∀ v, G.degree v ≤ 9)
    (rx : Release G (s b) x) (hw : w ∈ anchors G (s (!b)) x) :
    Complete G (exchange s b x w) ↔ Free G (insert w ((s b).erase x)) := by
  constructor
  · intro a
    simpa [exchange] using (a b).1.left
  intro ok
  obtain ⟨p,fill⟩ := h b
  have q := (p.opposite (degree x) rx.1 rx.2).2.1
  have hole : Hole (s (!b)) ((s b).erase x) x :=
    ⟨disjoint_left.mp p.disj rx.1,notMem_erase _ _⟩
  have base := (p.omit_vertex rx.1 rx.2).flip
  have next := ((base.four_exits degree hole q.card_eq).2 w hw).1.flip
  have hw' := (mem_anchors.mp hw).1
  have fresh : Hole ((s b).erase x) ((insert x (s (!b))).erase w) w :=
    ⟨fun m => disjoint_right.mp p.disj hw' (mem_of_mem_erase m),notMem_erase _ _⟩
  have good := next.fill fresh ok (next.feasible (degree w) fresh ok).2.1.le
  rw [erase_insert_of_ne (mem_anchors.mp hw).2.ne] at good
  have all : Filled (insert w ((s b).erase x)) (insert x ((s (!b)).erase w)) := by
    intro v
    specialize fill v
    simp only [mem_insert,mem_erase]
    tauto
  intro c
  by_cases e : c = b
  · subst c
    have ne : (!b) ≠ b := by cases b <;> decide
    simpa only [exchange,ite_eq_right ne,↓reduceIte] using And.intro good all
  have other : c = !b := by cases c <;> cases b <;> simp_all
  subst c
  have rev : Filled (insert x ((s (!b)).erase w)) (insert w ((s b).erase x)) :=
    fun v => (all v).symm
  simpa only [exchange,ite_eq_right e,Bool.not_not,↓reduceIte] using And.intro good.flip rev

#print axioms Complete.swap_iff
end ThreeEdges.Support
