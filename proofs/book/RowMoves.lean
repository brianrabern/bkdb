import Crossed

/-! # Actual moves of a row after the holds have been chosen -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}

variable {K : Holds V}

noncomputable abbrev chosen (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) := P.system G r (P.splitSix G r)

/-- The whole row of releases can use the same pool, including members
that are not highs and need not be in the same witness. -/
theorem Selected.release_pool (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (cur : (P.chosen G r).current K s) (xs : x ∈ R)
    (row : ∀ v ∈ R, Release G (s b) v ∧ P.clear G s b v ∧
      P.label G r v = P.label G r x) :
    ∃ T ⊆ anchors G (s (!b)) x, R.card ≤ T.card + 1 ∧
      ((P.label G r x).card = 5 → R.card ≤ T.card) ∧
      ∀ v ∈ R, ∀ w ∈ T, P.Player G r w ∧ P.name G r w = some (b,P.label G r x) ∧
        (P.chosen G r).current K (exchange s b v w) ∧ w ∈ anchors G (s (!b)) v := by
  let d := P.splitSix G r
  let A := P.rows G r d
  let i := (b,P.label G r x)
  have br := sel.best
  have a := sel.backed
  have cs : P.optimal G r d s := cur.1
  have rel (v) (hv : v ∈ R) := (row v hv).1
  have mob (v) (hv : v ∈ R) :=
    mobile_of_clear m br a cs.1 (rel v hv) (row v hv).2.1
  have key (v) (hv : v ∈ R) : carrier G (anchors G (s (!b)) v) = P.label G r x :=
    (label_eq m br cs.1 (mob v hv) (rel v hv)).symm.trans (row v hv).2.2
  have room (v) (hv : v ∈ R) :
      Room A.index s b v (A.inside s i) (codes i) ∧
      ∀ w ∈ A.inside s i, P.optimal G r d (exchange s b v w) := by
    have h := free_room m br a cs (rel v hv) (row v hv).2.1
    dsimp only at h
    rw [key v hv] at h
    exact h
  have hits (v) (hv : v ∈ R) : A.inside s i ⊆ anchors G (s (!b)) v := by
    have h := (direct d m br a cs.1 (mob v hv) (rel v hv)).1
    rw [key v hv] at h
    exact h
  obtain ⟨T,sub,num,slack,keep⟩ := System.spares sel.rules m.degree_le cur sel.separated
    (S := R) (room x xs).1 (fun v h => ⟨rel v h,(room v h).1.1⟩)
    (fun v h => (room v h).2)
  refine ⟨T,sub.trans (hits x xs),num,?_,?_⟩
  · intro five
    have sm : (carrier G (anchors G (s (!b)) x)).card ≤ 6 := by rw [key x xs,five]; decide
    have more := small_supply m br a cs (rel x xs) (mob x xs) sm
    dsimp only at more
    rw [key x xs] at more
    have one : (codes i).card = 1 := by simp [codes,i,five]
    change (A.inside s i).card + R.card ≤ T.card + (A.outside s i).card + (codes i).card at slack
    change (A.outside s i).card + 1 ≤ (A.inside s i).card at more
    omega
  intro v hv w hw
  obtain ⟨_,pl,n⟩ := (mem_pool d _).mp (sub hw)
  exact ⟨pl,n,keep v hv w hw,hits v hv (sub hw)⟩

/-- Any nonempty row of clear witness highs, even from different witnesses,
has a common set of legal moves. At order five no place is lost to holds. -/
theorem Selected.moves (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (cur : (P.chosen G r).current K s) (xs : x ∈ R)
    (row : ∀ v ∈ R, High G (s b) v ∧ P.clear G s b v ∧
      P.label G r v = P.label G r x) :
    ∃ T ⊆ anchors G (s (!b)) x, R.card ≤ T.card + 1 ∧
      ((P.label G r x).card = 5 → R.card ≤ T.card) ∧
      ∀ v ∈ R, ∀ w ∈ T, P.Player G r w ∧ P.label G r w = P.label G r x ∧
        (P.chosen G r).current K (exchange s b v w) ∧
        Step G b s (exchange s b v w) := by
  have rel (v) (hv : v ∈ R) : Release G (s b) v := by
    obtain ⟨J,W,w,h,dec,hi⟩ := (row v hv).1
    exact ⟨w.sub h,(w.saturated (cur.1.1.1 b).1 (m.degree_le _) h hi).1⟩
  obtain ⟨T,sub,num,five,use⟩ := sel.release_pool m cur xs (fun v h => ⟨rel v h,(row v h).2⟩)
  refine ⟨T,sub,num,five,?_⟩
  intro v hv w hw
  obtain ⟨pl,n,keep,hit⟩ := use v hv w hw
  obtain ⟨J,W,wit,h,dec,hi⟩ := (row v hv).1
  refine ⟨pl,by rw [label,n]; rfl,keep,J,dec,W,v,w,wit,h,hi,hit,?_,?_⟩
  · simp [exchange]
  cases b <;> simp [exchange]

#print axioms Selected.moves
end ThreeEdges.Support.Policy
