import NineShift

/-! # Two unheld replacements at a rotating tip -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

open LowTriangle

theorem two_trials (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (few : P.Fewest G r K b s) (q : Quiet G (s b) J W)
    (d : LowTriangle J W T x y) (mem : W ∈ ores G (s b)) :
    ∃ R : Finset V, 2 ≤ R.card ∧ ∀ w ∈ R, P.Trial G r K s b x w := by
  classical
  have cur := few.1
  obtain ⟨z,t⟩ := nine_trial m sel cur q.1 q.2.1 q.2.2.2 d
  obtain ⟨eq,five,perm⟩ := shift_five m sel few q d t mem
  have rx := t.rel
  have mob := mobile_of_clear m sel.best sel.backed cur.1.1 rx (clear_nine m sel cur q.1 q.2.1 q.2.2.2 d)
  let A := P.rows G r (P.splitSix G r)
  let D := carrier G (anchors G (s (!b)) x)
  let i := (b,D)
  have size : D.card = 5 := by rw [show D = _ from eq,five.card_eq]
  have bonus : extra G i = 1 := by
    unfold extra
    apply ite_eq_left
    exact ⟨size,show ∀ v ∈ D, Permitted G D v by rw [show D = _ from eq]; exact perm⟩
  let O := A.outside s i
  let I := A.inside s i
  have src : x ∈ O := source _ m sel.best cur.1.1 mob rx
  let R := I.filter fun w => (w,!b) ∉ K
  refine ⟨R,?_,fun _ h => seat_trial m sel cur rx mob (mem_filter.mp h).1 (mem_filter.mp h).2⟩
  have count := supply (index := A.index) (b := b) (s := s) (R := I) (S := {x})
    (D := codes i) (fun _ h => (mem_filter.mp h).2) (singleton_subset_iff.mpr src)
    (fun _ h => ⟨cur.2 _ _ h,fun k => System.unheld sel.rules m.degree_le cur
      sel.separated.realized.1 rx ((mem_singleton.mp k) ▸ h)⟩) sel.separated.balanced
  have one : (codes i).card = 1 := by simp [codes,i,size]
  rw [one,card_singleton] at count
  change I.card + 1 ≤ R.card + O.card + 1 at count
  have bound : O.card + extra G i + 1 ≤ I.card :=
    weighted_supply m sel.best sel.backed cur.1 rx mob (size.le.trans (by decide))
  omega

#print axioms two_trials
end ThreeEdges.Support.Policy
