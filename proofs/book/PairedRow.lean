import ActiveRow

/-! # One ordinary tag supplies the entire paired row -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


def Row (G : SimpleGraph V) [DecidableRel G.Adj] (X R : Finset V) (x : V) :=
  ∀ v ∈ R, Release G X v ∧ (v = x ∨ G.Adj x v)

theorem Row.common (sel : P.Selected G r K) (cur : (P.chosen G r).current K s)
    (row : Row G (s b) R x) (xs : x ∈ R) (hv : v ∈ R) :
    anchors G (s (!b)) x = anchors G (s (!b)) v := by
  rcases (row _ hv).2 with rfl | e
  · rfl
  exact sel.separated.common s cur b _ _ (row _ xs).1 (row _ hv).1 e

theorem Row.pivot (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (cur : (P.chosen G r).current K s)
    (row : Row G (s b) R x) (xs : x ∈ R) (hv : v ∈ R) : Row G (s b) R v := by
  intro y hy
  refine ⟨(row _ hy).1,or_iff_not_imp_left.mpr fun ne =>
    release_sees m sel cur.1.1 (row _ hv).1 _ ?_ ne⟩
  rw [← row.common sel cur xs hv,row.common sel cur xs hy]
  exact mem_carrier.mpr (.inr fun _ h => (mem_anchors.mp h).2)

theorem Selected.paired (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (cur : (P.chosen G r).current K s) (xs : x ∈ R) (row : Row G (s b) R x)
    (big : Large G x) (off : ¬ P.clear G s b x) :
    let Q := anchors G (s (!b)) x
    ∃ T ⊆ Q, R.card ≤ T.card + 1 ∧ P.Domain G r K b (carrier G Q) (R ∪ T) s := by
  classical
  intro Q
  have br := sel.best
  have cs := cur.1.1
  have rx := (row _ xs).1
  have q := rx.face m cs.1
  have cx : Completes G Q x := fun _ h => (mem_anchors.mp h).2
  unfold clear at off
  push Not at off
  obtain ⟨A,a,mark,xa⟩ := off
  obtain ⟨z,za⟩ := a.extendsTo
  have zq := opposite_mem cs.1 a xa za
  let E := carrier G A
  let D := carrier G Q
  let B := E \ A
  have bz := big.five m (a.four.insert za) (mem_insert_of_mem xa) (mem_insert_self ..)
  have many := (large_pair m bz q.four a.four ((cs.1 b).1.disj.mono a.sub q.sub).symm
    zq xa za cx).2
  have e : P.has G r b E := cs.transfer ⟨br.1,rfl⟩ ⟨mark,A,a,rfl⟩
  have d : P.has G r (!b) D := by
    apply cs.transfer ⟨br.1,rfl⟩
    refine ⟨?_,Q,q,rfl⟩
    rw [sel.read s cs]
    intro no
    have h := card_sdiff_of_subset (contained G Q)
    change (D \ Q).card = D.card - Q.card at h
    have five : D.card = 5 := no.1
    change 3 ≤ (D \ Q).card at many
    have four : Q.card = 4 := q.four.card_eq
    omega
  have left (v) (h : v ∈ R) : Large G v ∧ v ∈ E ∧ v ∈ D := by
    have cv : Completes G Q v := by
      unfold Q
      rw [row.common sel cur xs h]
      exact fun _ k => (mem_anchors.mp k).2
    have va := through_movable m cs.1 (sel.backed.transfer br cs) rx (.inr big)
      (row v h).1.1 cv a xa
    exact ⟨big.five m (a.four.insert za) (mem_insert_of_mem xa) (mem_insert_of_mem va),
      contained G A va,mem_carrier.mpr (.inr cv)⟩
  have comp (w) (h : w ∈ B) := (mem_carrier.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2
  have sub : B ⊆ Q := fun _ h => opposite_mem cs.1 a xa (comp _ h)
  have right (w) (h : w ∈ B) : Large G w ∧ w ∈ E ∧ w ∈ D :=
    ⟨big.five m (a.four.insert (comp _ h)) (mem_insert_of_mem xa) (mem_insert_self ..),
      (mem_sdiff.mp h).1,contained G Q (sub h)⟩
  have same (v) (hv : v ∈ R) (w) (hw : w ∈ B) :=
    (paired_swap m br cur.1 e d (row _ hv).1 (left _ hv).1 (left _ hv).2.1 (left _ hv).2.2
      (right _ hw).2.1 (right _ hw).2.2 (q.sub (sub hw))).2.1
  have zb : z ∈ B := mem_sdiff.mpr ⟨mem_carrier.mpr (.inr za),za.outside⟩
  let tag := P.tag G r
  have zone (w) (h : w ∈ B) : tag w ∈ ({tag x} : Finset _) := mem_singleton.mpr (same x xs w h)
  have inc : R ⊆ (s b).filter fun v => tag v ∈ ({tag x} : Finset _) := fun v h =>
    mem_filter.mpr ⟨(row v h).1.1,mem_singleton.mpr ((same v h z zb).symm.trans (same x xs z zb))⟩
  have bound : ((s b).filter fun v => tag v ∈ ({tag x} : Finset _)).card ≤ B.card := by
    apply le_trans _ (paired_count m cs.1 rx a xa big)
    apply card_le_card
    intro v h
    obtain ⟨vs,id⟩ := mem_filter.mp h
    have nx := two_records br e d (left _ xs).2.1 (left _ xs).2.2
    have key := ((ordinary (w := v) nx).mp (mem_singleton.mp id)).2 (!b)
    exact mem_sdiff.mpr ⟨(mem_key.mp (key.ge (mem_key.mpr ⟨d,(left _ xs).2.2⟩))).2,
      fun k => Finset.disjoint_left.mp (cs.1 b).1.disj vs (q.sub k)⟩
  have count := Support.supply (s := s) (b := b) zone inc (fun v h => ⟨cur.2 _ _ h,
    fun hv => System.unheld sel.rules m.degree_le cur sel.separated.realized.1 (row v hv).1 h⟩)
    sel.separated.balanced
  rw [card_singleton] at count
  let T := B.filter fun w => (w,!b) ∉ K
  refine ⟨T,(filter_subset ..).trans sub,by unfold T; omega,cur,.inr ⟨E,e,d,?_⟩,?_,?_⟩
  · intro v h
    exact (mem_union.mp h).elim (left v) (fun k => right v (mem_filter.mp k).1)
  · intro v h held
    rcases mem_union.mp h with a | a
    · exact Finset.disjoint_left.mp (cs.1 b).1.disj (row v a).1.1 (cur.2 _ _ held)
    exact (mem_filter.mp a).2 held
  intro v h vs
  exact (row v ((mem_union.mp h).resolve_right (fun k =>
    Finset.disjoint_left.mp (cs.1 b).1.disj vs (q.sub (sub (mem_filter.mp k).1))))).1

#print axioms Selected.paired
end ThreeEdges.Support.Policy
