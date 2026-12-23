import CrossingHall
import KernelColour

/-! # Orient the assigned crossing edges towards their recipients

Unassigned edges retain both directions. Consequently each vertex loses
exactly the required number of outgoing neighbours or more.
-/

namespace BK9.V3.CrossingExcess
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} {f : V × Bool → V × V} {u v : V}

/-- Each selected edge points only towards the vertex that requested it. -/
def incoming (A B : Finset V) (f : V × Bool → V × V) (u v : V) : Prop :=
  (u ∈ A ∧ v ∈ B ∧ f (u,false) = (u,v)) ∨
  (u ∈ B ∧ v ∈ A ∧ ∃ i, f (u,i) = (v,u))

def arc (G : SimpleGraph V) (A B : Finset V) (f : V × Bool → V × V) (u v : V) : Prop :=
  G.Adj u v ∧ ¬ incoming A B f u v

omit [DecidableRel G.Adj] in
theorem orientation (dis : Disjoint A B)
    (ind : (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ∨ (∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b))
    (inj : Set.InjOn f ↑(requests A B)) :
    ∃ X Y, A ∪ B = X ∪ Y ∧ KernelOrientation G X Y (arc G A B f) := by
  have left (a) (ha : a ∈ A) : (a,false) ∈ requests A B := by simp [requests,ha]
  have right (b) (hb : b ∈ B) (i : Bool) : (b,i) ∈ requests A B := by
    cases i <;> simp [requests,hb]
  have oriented : ∀ a b, G.Adj a b → arc G A B f a b ∨ arc G A B f b a := by
    intro a b e
    by_cases ab : incoming A B f a b
    · right
      refine ⟨e.symm, ?_⟩
      rintro (⟨ba,ab',eq⟩ | ⟨bb,aa,i,eq⟩) <;>
        rcases ab with ⟨ha,hb,m⟩ | ⟨ha,hb,j,m⟩
      · exact disjoint_left.mp dis ha ab'
      · exact e.ne (congrArg Prod.fst (inj (right a ha j) (left b ba) (m.trans eq.symm)))
      · exact e.ne (congrArg Prod.fst (inj (left a ha) (right b bb i) (m.trans eq.symm)))
      · exact disjoint_left.mp dis aa ha
    · exact .inl ⟨e,ab⟩
  rcases ind with leftInd | rightInd
  · refine ⟨A,B,rfl,leftInd,fun _ _ r => r.1,oriented,?_⟩
    intro a ha b hb e
    refine ⟨e, ?_⟩
    rintro (⟨aa,_,_⟩ | ⟨_,ba,_⟩)
    · exact disjoint_left.mp dis aa ha
    · exact disjoint_left.mp dis ba hb

  · refine ⟨B,A,union_comm ..,rightInd,fun _ _ r => r.1,oriented,?_⟩
    intro a ha b hb e
    refine ⟨e, ?_⟩
    rintro (⟨_,bb,_⟩ | ⟨ab,_,_⟩)
    · exact disjoint_left.mp dis hb bb
    · exact disjoint_left.mp dis ha ab

variable (dis : Disjoint A B)
    (pick : ∀ i ∈ requests A B, f i ∈ options G A B i)
include dis pick

theorem assigned_left (hu : u ∈ A) :
    ∃ v ∈ B, G.Adj u v ∧ ¬ arc G A B f u v := by
  obtain ⟨g,inc⟩ := mem_filter.mp (pick (u,false) (by simp [requests,hu]))
  generalize feq : f (u,false) = p at g inc
  obtain ⟨ha,hb,e⟩ := mem_cutEdges.mp g
  change u = p.1 ∨ u = p.2 at inc
  have eq : u = p.1 := inc.resolve_right fun a =>
    disjoint_left.mp dis hu (a.symm ▸ hb)
  refine ⟨_,hb,eq.symm ▸ e, fun r => r.2 (.inl ⟨hu,hb,?_⟩)⟩
  exact feq.trans (Prod.ext eq.symm rfl)

theorem assigned_right (hu : u ∈ B) (i : Bool) :
    ∃ v ∈ A, G.Adj u v ∧ ¬ arc G A B f u v ∧ f (u,i) = (v,u) := by
  obtain ⟨g,inc⟩ := mem_filter.mp (pick (u,i) (by cases i <;> simp [requests,hu]))
  generalize efg : f (u,i) = p at g inc
  obtain ⟨ha,hb,e⟩ := mem_cutEdges.mp g
  change u = p.1 ∨ u = p.2 at inc
  have eq : u = p.2 := inc.resolve_left fun a =>
    disjoint_left.mp dis (a.symm ▸ ha) hu
  have feq : f (u,i) = (p.1,u) := efg.trans (Prod.ext rfl eq.symm)
  exact ⟨_,ha,eq.symm ▸ e.symm,fun r => r.2 (.inr ⟨hu,ha,i,feq⟩),efg.symm.trans feq⟩

end BK9.V3.CrossingExcess
