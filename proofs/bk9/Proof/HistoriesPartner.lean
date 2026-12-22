import HistoriesDisplay

/-! XV §6. At the terminal display an extra candidate on the first index
is either another exterior contact on H, or it is on a counted B node.
Both force completion of the second index. -/
namespace BK9.V3.Histories.Display
open Finset SimpleGraph Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G M J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel M.Adj]
  {A : MovingSystem G} {s t : A.State} {W U S : Finset V} {l b u x w : V}
  {X Y : A.Node} (d : Display A t M W U l b X Y)
include d

theorem off_ref (hu : u ∈ U) : Off A.ref.state.right u :=
  (A.at_state t).stage.off_H A.min (A.at_state t).back (mem_sdiff.mp (d.fixed hu t)).1 (d.off hu)

theorem membership (hu : u ∈ U) (s : A.State) (Z : A.Node) :
    u ∈ movingCarrier G A.ref Z.val ↔ Completes G (s.val.rows Z.val) u := by
  rw [mem_movingCarrier]
  refine ⟨fun h => A.completes h.1 (mem_sdiff.mp (d.fixed hu s)).1,fun h => ⟨?_,d.off_ref hu⟩⟩
  rw [← A.support_eq s Z]
  exact .inr h

theorem two_count (xl : x ≠ l) (xrow : x ∈ A.ref.rows X.val)
    (xs : x ∈ A.H s) (ls : l ∈ A.H s) :
    t.val.rows X.val ∈ counted G t.val.state.B := by
  have js := A.at_state s
  have jt := A.at_state t
  let F := actualRows G A.p A.D t.val X.val
  have pair : insert x (insert l (s.val.rows X.val)) ⊆ F :=
    insert_subset (actualRows_in jt.back _ xrow)
      (insert_subset (actualRows_in jt.back _ d.left) (actualRows_in (A.between t s) _))
  have fs := A.four s X
  have dis := (js.stage.tied.stable A.min).primary.disj
  have xout : x ∉ s.val.rows X.val := fun h => disjoint_right.mp dis xs (fs.sub h)
  have lout : l ∉ s.val.rows X.val := fun h => disjoint_right.mp dis ls (fs.sub h)
  have le := card_le_card pair
  rw [card_insert_of_notMem (by simp [xl,xout]),card_insert_of_notMem lout,fs.four.card_eq] at le
  have h := (jt.stage.tied.stable A.min).primary.flip
  have wt := d.witness.enlarge (show A.H t \ A.D ⊆ A.H t from sdiff_subset)
  have lt : l ∉ t.val.rows X.val := fun hrow =>
    disjoint_left.mp h.disj (wt.sub d.triangle.hx) ((A.four t X).sub hrow)
  obtain ⟨z,mem,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert l (t.val.rows X.val)).card < F.card by
      rw [card_insert_of_notMem lt,(A.four t X).four.card_eq]; omega)
  rw [mem_insert,not_or] at out
  have full := ((A.four t X).support A.min mem).resolve_left out.2
  rw [d.index] at full ⊢
  exact wt.isolated h jt.stage.tied.filled.flip A.min d.tip.1 d.tip.2.ge full out.1

theorem missing (hu : u ∈ U) (xl : x ≠ l) (xrow : x ∈ A.ref.rows X.val)
    (xs : x ∈ A.H s) (ls : l ∈ A.H s) (ux : G.Adj u x)
    (outside : u ∉ movingCarrier G A.ref X.val) : u ∈ movingCarrier G A.ref Y.val := by
  have jt := A.at_state t
  have hi := A.ref_four X
  have hj := A.ref_four Y
  have no := mt (d.membership hu t X).mpr outside
  have uw := (mem_filter.mp (d.triangle.low hu)).1
  have lt := (mem_sdiff.mp (d.witness.sub d.triangle.hx)).1
  have bt := (mem_sdiff.mp (d.witness.sub d.triangle.hy)).1
  have ul := d.witness.edges (d.triangle.first _ hu).symm
  have ub := d.witness.edges (d.triangle.second _ hu).symm
  apply (d.membership hu t Y).mpr
  by_contra miss
  rcases jt.stage.tied.filled x with xb|xh
  · have xt := jt.stage.occupant A.min (A.four t X) (actualRows_in jt.back _ xrow) xb
    have part := (A.changing t X).partial_contact A.min jt.stage xt ux no
    have ext : ∀ v ∈ ({l,b} : Finset V), External G A.p A.D A.ref t.val u v := by
      simp only [mem_insert,mem_singleton]
      rintro _ (rfl|rfl)
      · exact external_of_row A.min jt hi d.left lt ul no
      exact external_of_row A.min jt hj d.right bt ub miss
    exact two_counted A.min jt d.witness uw (card_pair d.triangle.ne).ge ext
      (.inl (d.off hu)) (hi.sub xrow) part ⟨_,d.two_count xl xrow xs ls,xt⟩
  have xb : x ≠ b := fun eq => d.distinct (A.one_index xrow (eq.symm ▸ d.right))
  exact miss (((three_complete A.min jt d.witness uw xl xb d.triangle.ne hi hi hj
    xrow d.left d.right xh lt bt ux ul ub).resolve_left no).resolve_left no)

variable [DecidableRel J.Adj]

theorem cyclic (hu : u ∈ U) (witness : Witness G (A.H s \ A.D) J S) (us : u ∈ S)
    (hit : u ∈ movingCarrier G A.ref Y.val)
    (row : w ∈ A.ref.rows Y.val) (now : w ∈ A.H s) (fresh : w ∉ anchors J S u) :
    Cyclic G (A.H s \ A.D) u w ∧ cost G (A.H s) = cost G ((A.H s).erase u) + 5 :=
  reentry_gain A.min (A.at_state s) witness us (A.ref_four Y) (d.old hu)
    (mem_movingCarrier.mp hit).1 row now fresh

end BK9.V3.Histories.Display
