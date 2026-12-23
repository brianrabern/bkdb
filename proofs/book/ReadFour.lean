import RegisterFour
import Labels

/-! # From a local trial to a canonical label

A trial at a maximum puts x into its carrier's four. Hence x sees
the entire carrier. No choice of witnessing partition is necessary
to name a vertex. Look for the unique recorded carrier containing it,
on either side of the reference partition.
-/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Policy V}
    {r s t : Sides V} {b : Bool} {x y w : V} {D : Finset V}

noncomputable def name (P : Policy V) (G : SimpleGraph V)
    (r : Sides V) (x : V) : Option (Bool × Finset V) := by
  classical
  exact if h : ∃! p : Bool × Finset V, P.has G r (!p.1) p.2 ∧ x ∈ p.2
    then some h.exists.choose else none

omit [DecidableRel G.Adj] [DecidableEq I] in
theorem name_spec {i : Bool × Finset V} (n : P.name G r x = some i) :
    P.has G r (!i.1) i.2 ∧ x ∈ i.2 := by
  unfold name at n
  split at n
  · rename_i h
    rw [← Option.some.inj n]
    exact h.exists.choose_spec
  contradiction

omit [DecidableRel G.Adj] [DecidableEq I] in
/-- A recorded carrier has exactly the same four places in each
state, though the occupants may change. -/
theorem has.occupants (h : P.has G s b D) (free : Free G (s b)) :
    Face G (s b) (D ∩ s b) ∧ carrier G (D ∩ s b) = D := by
  obtain ⟨Q,f,rfl⟩ := h.2
  rw [f.read free]
  exact ⟨f,rfl⟩

variable (m : Reverse.Minimum G) (br : P.Best G r) (cs : P.With G r s)
    (mob : P.mobile G s b x) (rx : Release G (s b) x)

omit [DecidableRel G.Adj] [DecidableEq I] in
theorem has.member (free : Free G (s b)) (h : P.has G s b D)
    (mem : x ∈ D) (own : x ∈ s b) (hw : w ∈ D) (ne : w ≠ x) : G.Adj x w := by
  obtain ⟨f,eq⟩ := h.occupants free
  exact f.sees (mem_inter.mpr ⟨mem,own⟩) (eq.symm ▸ hw) ne

include m br cs rx

omit [DecidableEq I] in
theorem mobile_of_trial (off : P.clear G s b x) (test : P.trial G s b x w) :
    P.mobile G s b x := by
  have ct := keep_trial m br cs rx off test
  have f := rx.face m cs.1
  have c : Completes G (anchors G (s (!b)) x) x := fun _ h => (mem_anchors.mp h).2
  have ne : (!b) ≠ b := by cases b <;> decide
  have d : P.has G (exchange s b x w) (!b)
      (carrier G ((insert x (anchors G (s (!b)) x)).erase w)) := by
    refine ⟨test.2.2.2,_,?_,rfl⟩
    simpa only [exchange,ite_eq_right ne] using f.replace c test.1
  obtain ⟨eq,key⟩ := recognize (ct.2.trans cs.2.symm).le cs.1 f d (f.shrink c test.2.2.1)
  rw [eq] at d key
  have now : x ∈ exchange s b x w (!b) := by simp [exchange,ne]
  refine ⟨off,key.1,?_⟩
  intro v out ext
  rw [erase_insert c.outside] at ext
  exact (d.member (ct.1 _).1.left (mem_carrier.mpr (.inr c)) now
    (mem_carrier.mpr (.inr ext)) (fun e => out (mem_insert.mpr (.inl e)))).symm

include mob

omit br [DecidableEq I] in
theorem recorded : P.has G s (!b) (carrier G (anchors G (s (!b)) x)) ∧
    ∀ v ∈ carrier G (anchors G (s (!b)) x), v ≠ x → G.Adj x v := by
  refine ⟨⟨mob.2.1,_,rx.face m cs.1,rfl⟩,?_⟩
  intro v hv ne
  rcases mem_carrier.mp hv with h | h
  · exact (mem_anchors.mp h).2
  have c : Completes G (anchors G (s (!b)) x) x := fun _ a => (mem_anchors.mp a).2
  apply SimpleGraph.Adj.symm
  apply mob.2.2 v (by simp [ne,h.outside])
  rwa [erase_insert c.outside]

omit [DecidableEq I] in
theorem unique {ySide : Bool} (h : P.has G r (!ySide) D) (mem : x ∈ D) :
    (ySide,D) = (b,carrier G (anchors G (s (!b)) x)) := by
  have a := With.transfer (show P.With G r r from ⟨br.1,rfl⟩) cs h
  obtain ⟨Q,f,e⟩ := a.2
  by_cases eq : ySide = b
  · subst ySide
    have r := rx.identify m cs.1 f (e.symm ▸ mem)
    rw [← e,r]
  have other := Bool.eq_not_of_ne eq
  rw [other,Bool.not_not] at f
  have a' : P b (carrier G Q) := by
    have u := a.1
    rw [other,Bool.not_not,← e] at u
    exact u
  have inside := mem_inter.mpr (show x ∈ carrier G Q ∧ x ∈ s b from ⟨e.symm ▸ mem,rx.1⟩)
  rw [f.read (cs.1 b).1.left] at inside
  exact (mob.1 _ f a' inside).elim

omit [DecidableEq I] in
theorem read_name : P.name G r x = some (b,carrier G (anchors G (s (!b)) x)) := by
  have h := With.transfer cs (show P.With G r r from ⟨br.1,rfl⟩) (recorded m cs mob rx).1
  unfold name
  split
  · rename_i e
    exact congrArg some (unique m br cs mob rx e.exists.choose_spec.1 e.exists.choose_spec.2)
  · rename_i no
    apply (no ?_).elim
    exact ⟨(b,_),⟨h,mem_carrier.mpr (.inr fun _ hv => (mem_anchors.mp hv).2)⟩,
      fun _ a => unique m br cs mob rx a.1 a.2⟩

#print axioms mobile_of_trial
#print axioms read_name
end ThreeEdges.Support.Policy
