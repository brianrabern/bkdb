import Supply
import Closed

/-! # Local conditions on the motion of a vacancy

At an open label use a reachable vacancy with a legal insertion.
At a closed label the capacity bound follows from the six-vertex
bound and the two ends of a single exchange.
-/

namespace ThreeEdges.Support.Rows
open Finset SimpleGraph BK9 BK9.V3.Partition Relation

variable {V I L : Type} [DecidableEq V] [DecidableEq I] [DecidableEq L]
    {A : Rows V I L} {s q : Sides V} {i j : L} {x y : V}

/-- The only restriction on an intermediate exchange used in the count
is that it touches no private vertex on that vertex's release side. -/
def Link (A : Rows V I L) (r t : Sides V) :=
  ∃ b v w, t b = insert v ((r b).erase w) ∧ t (!b) = r (!b) ∧
    ∀ k, A.side k = b → A.index v ∉ A.codes k ∧ A.index w ∉ A.codes k

omit [DecidableEq L] in
theorem record (path : ReflTransGen A.Link s q) (k : L) :
    A.outside q k = A.outside s k := by
  induction path with
  | refl => rfl
  | @tail r t _ step ih =>
    rw [← ih]
    obtain ⟨b,v,w,e,g,away⟩ := step
    unfold outside
    by_cases h : A.side k = b
    · obtain ⟨nv,nw⟩ := away k h
      rw [h,e]
      ext u
      simp only [pool,mem_filter,mem_insert,mem_erase]
      grind
    have other : A.side k = !b := by cases b <;> cases e : A.side k <;> simp_all
    rw [other,g]

def fill (q : Sides V) (b : Bool) (y : V) : Sides V :=
  fun c => if c = b then insert y (q c) else q c

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Initial and final holes may be on different sides. -/
def Opening (A : Rows V I L) (G : SimpleGraph V) [DecidableRel G.Adj]
    (keep : Sides V → Prop) (s : Sides V) (x : V) (j : L) :=
  ∃ q y, ReflTransGen A.Link (fun b => (s b).erase x) q ∧ A.index y ∈ A.codes j ∧
    Primary G (q (A.side j)) (q (!A.side j)) ∧
    Hole (q (A.side j)) (q (!A.side j)) y ∧
    (∀ v, v ≠ y → v ∈ q (A.side j) ∨ v ∈ q (!A.side j)) ∧
    Free G (insert y (q (A.side j))) ∧ keep (fill q (A.side j) y)

omit [DecidableEq L] in
theorem exit_of_opening {keep : Sides V → Prop} (degree : ∀ v, G.degree v ≤ 9)
    (o : A.Opening G keep s x j) :
    A.ExitAt (fun t => Complete G t ∧ keep t) s x j := by
  obtain ⟨q,y,path,code,p,hole,all,ok,permit⟩ := o
  have good := p.fill hole ok (p.feasible (degree y) hole ok).2.1.le
  have done : Filled (insert y (q (A.side j))) (q (!A.side j)) := by
    intro v
    by_cases e : v = y
    · exact .inl (mem_insert.mpr (.inl e))
    exact (all v e).imp_left mem_insert_of_mem
  refine ⟨_,y,⟨?_,permit⟩,mem_filter.mpr ⟨by simp [fill],code⟩,?_⟩
  · intro b
    have ne : (!A.side j) ≠ A.side j := by cases A.side j <;> decide
    by_cases e : b = A.side j
    · subst b
      simpa [fill,ne] using And.intro good done
    have other : b = !A.side j := by cases b <;> cases h : A.side j <;> simp_all
    rw [other]
    have rev : Filled (q (!A.side j)) (insert y (q (A.side j))) := fun v => (done v).symm
    simpa [fill,ne] using And.intro good.flip rev
  intro k
  have start : A.outside (fun b => (s b).erase x) k = (A.outside s k).erase x := by
    simp only [outside,pool,filter_erase]
  rw [← start,← record path]
  have missing : y ∉ q (A.side k) := by
    rcases (show A.side k = A.side j ∨ A.side k = !A.side j by
      cases A.side k <;> cases A.side j <;> decide) with e | e
    · rw [e]; exact hole.1
    · rw [e]; exact hole.2
  ext u
  simp only [outside,pool,mem_erase,mem_filter,fill]
  split <;> grind

/-- A closed class has order at most six. When there is only one
mobile occupant and four occupants in all, both ends of an exchange
are tight. A remaining class member sees at least four of its five. -/
structure ClosedRow (A : Rows V I L) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (E : Arrows V L) (j : L) : Prop where
  small : (A.carrier j).card ≤ 6
  seats : 4 ≤ (A.carrier j ∩ s (!A.side j)).card
  away : E.enter j ⊆ A.carrier j \ (A.carrier j ∩ s (!A.side j))
  mobile : (E.leave j).Nonempty
  exchange : (E.leave j).card = 1 → (A.carrier j ∩ s (!A.side j)).card = 4 →
    ∃ X F v w, G.IsNClique 5 F ∧ F ⊆ A.carrier j ∧ Disjoint F X ∧
      v ∈ F ∧ w ∈ F ∧ v ≠ w ∧ Tight G X v ∧ Tight G X w ∧
      ∀ z ∈ A.carrier j \ F, z ∈ X ∧ 4 ≤ degIn G F z

omit [DecidableEq I] in
theorem ClosedRow.bound {E : Arrows V L} (h : A.ClosedRow G s E j) (m : Reverse.Minimum G) :
    (E.enter j).card ≤ (E.leave j).card := by
  have limit := card_le_card h.away
  have count := card_sdiff_add_card_eq_card
    (show A.carrier j ∩ s (!A.side j) ⊆ A.carrier j from inter_subset_left)
  have small := h.small
  have four := h.seats
  have mobile := card_pos.mpr h.mobile
  by_contra! bad
  obtain ⟨X,F,v,w,five,sub,dis,hv,hw,ne,a,b,rest⟩ := h.exchange (by omega) (by omega)
  have size := five.card_eq
  have := card_sdiff_add_card_eq_card sub
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A.carrier j \ F).card by omega)
  exact (Tight.no_third m five dis (rest z hz).1 hv hw ne a b).not_ge (rest z hz).2

def Routes (A : Rows V I L) (G : SimpleGraph V) [DecidableRel G.Adj]
    (keep : Sides V → Prop) (s : Sides V) (i : L) (x : V) :=
  ∃ E : Arrows V L, A.OpenRow s E i ∧ ∀ j, (E.enter j).Nonempty →
    A.ClosedRow G s E j ∨ A.OpenRow s E j ∧ A.Opening G keep s x j

theorem component_of_routes {keep : Sides V → Prop} (m : Reverse.Minimum G)
    (routes : A.Routes G keep s i x) :
    A.Component (fun t => Complete G t ∧ keep t) s i x := by
  obtain ⟨E,a,rows⟩ := routes
  refine ⟨E,a,fun j => ?_⟩
  rcases (E.enter j).eq_empty_or_nonempty with e | h
  · exact .inl (by simp [e])
  exact (rows j h).imp (fun c => c.bound m)
    (fun p => ⟨p.1,exit_of_opening m.degree_le p.2⟩)

#print axioms component_of_routes
end ThreeEdges.Support.Rows
