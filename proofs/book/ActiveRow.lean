import DomainWalk

/-! # From the initial count to a walk for each spare -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

open Relation
variable {U L : Finset V}

theorem Selected.domain (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (cur : (P.chosen G r).current K s) (xs : x ∈ R)
    (row : ∀ v ∈ R, Release G (s b) v ∧ P.clear G s b v ∧ (v = x ∨ G.Adj x v)) :
    ∃ T ⊆ anchors G (s (!b)) x, R.card ≤ T.card + 1 ∧
      ((P.label G r x).card = 5 → R.card ≤ T.card) ∧
      P.Domain G r K b (P.label G r x) (R ∪ T) s := by
  have cs := cur.1.1
  have mob (v) (hv : v ∈ R) := mobile_of_clear m sel.best sel.backed cs
    (row v hv).1 (row v hv).2.1
  have name (v) (hv : v ∈ R) := read_name m sel.best cs (mob v hv) (row v hv).1
  have same (v) (hv : v ∈ R) : P.label G r v = P.label G r x := by
    rcases (row v hv).2.2 with rfl | e
    · rfl
    rw [label_eq m sel.best cs (mob _ hv) (row _ hv).1,
      label_eq m sel.best cs (mob _ xs) (row _ xs).1,
      sel.separated.common s cur b x v (row _ xs).1 (row _ hv).1 e]
  obtain ⟨T,sub,num,five,use⟩ := sel.release_pool m cur xs
    (fun v h => ⟨(row v h).1,(row v h).2.1,same v h⟩)
  have far (v) (hv : v ∈ T) := Finset.disjoint_right.mp (cs.1 b).1.disj (mem_anchors.mp (sub hv)).1
  refine ⟨T,sub,num,five,cur,?_,?_,?_,?_⟩
  · intro v h
    rcases mem_union.mp h with a | a
    · exact player_of_mobile m sel.best cs (mob _ a) (row _ a).1
    exact (use x xs v a).1
  · intro v h
    rcases mem_union.mp h with a | a
    · rw [← same _ a,label_eq m sel.best cs (mob _ a) (row _ a).1]
      exact name v a
    exact (use x xs v a).2.1
  · intro v h held
    rcases mem_union.mp h with a | a
    · exact Finset.disjoint_left.mp (cs.1 b).1.disj (row v a).1.1 (cur.2 _ _ held)
    have bad := (use x xs v a).2.2.1.2 _ _ held
    have diff : v ≠ x := (mem_anchors.mp (sub a)).2.ne.symm
    have ne : (!b) ≠ b := by cases b <;> decide
    simp [exchange,ne,diff] at bad
  exact fun v h vs => (row v ((mem_union.mp h).resolve_right (fun k => far v k vs))).1

/-- The departure and all reverse trials of the resulting position
are supplied by the same domain. -/
theorem Domain.depart (a : P.Domain G r K b D U s)
    (m : Reverse.Minimum G) (sel : P.Selected G r K) (sink : Sink (P.Move G r K b) s)
    (j : Witness G (s b) J W) (xw : x ∈ W) (high : 5 ≤ degIn J W x)
    (safe : ¬ Detachable J W x) (xu : x ∈ U) (yu : y ∈ U) (ys : y ∈ s b) (ne : y ≠ x)
    (wu : w ∈ U) (ws : w ∈ s (!b))
    (slack : ∀ v ∈ W, Release G (s b) v → v ∉ L → 5 ≤ degIn G W v) :
    let t := exchange s b x w
    P.Move G r K b s t ∧ P.Domain G r K b D U t ∧
    ∃ p : ThreeEdges.Walk G (W.erase x) L x, ∀ v ∈ U ∩ t b, p.trial v x := by
  intro t
  have xy := a.adjacent xu yu ne.symm
  have move := a.exchange_high m sel xu wu ws j xw high ⟨y,a.release y yu ys,xy⟩ safe
  have yw : y ∈ W := by
    have h := (j.saturated (a.cur.1.1.1 b).1 (m.degree_le _) xw high).2.2.1
    exact (mem_anchors.mp (h.ge (mem_anchors.mpr ⟨ys,xy⟩))).1
  refine ⟨move,a.along m sel (.single move),a.walk m sel sink j xw slack xu
    (mem_erase.mpr ⟨ne,yw⟩) yu move ?_ ?_ inter_subset_left inter_subset_right⟩
  · have far : x ≠ w := fun e => Finset.disjoint_left.mp (a.cur.1.1.1 b).1.disj
      (j.sub xw) (e.symm ▸ ws)
    simp [exchange,far]
  simp only [exchange,↓reduceIte]
  exact (erase_subset_erase x j.sub).trans (subset_insert ..)

/-- One uniform choice of the spares works for every future position.
This statement takes no persistence, capacity or trial-law hypothesis. -/
theorem Selected.active (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (cur : (P.chosen G r).current K s) (sink : Sink (P.Move G r K b) s)
    (xs : x ∈ R) (mate : ∃ y ∈ R, y ≠ x)
    (row : ∀ v ∈ R, Release G (s b) v ∧ P.clear G s b v ∧ (v = x ∨ G.Adj x v))
    (j : Witness G (s b) J W) (xw : x ∈ W) (high : 5 ≤ degIn J W x)
    (safe : ¬ Detachable J W x)
    (slack : ∀ v ∈ W, Release G (s b) v → v ∉ L → 5 ≤ degIn G W v) :
    ∃ T ⊆ anchors G (s (!b)) x, T.card = R.card - 1 ∧
      P.Domain G r K b (P.label G r x) (R ∪ T) s ∧
      ∀ w ∈ T, P.Move G r K b s (exchange s b x w) ∧
      ∃ p : ThreeEdges.Walk G (W.erase x) L x, ∀ v ∈ insert w (R.erase x), p.trial v x := by
  obtain ⟨Q,sub,num,_,a⟩ := sel.domain m cur xs row
  obtain ⟨T,tq,size⟩ := exists_subset_card_eq (show R.card - 1 ≤ Q.card by omega)
  have sub' : R ∪ T ⊆ R ∪ Q := union_subset_union Subset.rfl tq
  have small : P.Domain G r K b (P.label G r x) (R ∪ T) s :=
    ⟨cur,fun _ h => a.player _ (sub' h),fun _ h => a.name _ (sub' h),
      fun _ h => a.loose _ (sub' h),fun _ h => a.release _ (sub' h)⟩
  refine ⟨T,tq.trans sub,size,small,?_⟩
  intro w hw
  obtain ⟨y,hy,ne⟩ := mate
  obtain ⟨e,_,p,trial⟩ := small.depart m sel sink j xw high safe (mem_union_left T xs)
    (mem_union_left T hy) (row y hy).1.1 ne (mem_union_right R hw) (mem_anchors.mp (sub (tq hw))).1 slack
  refine ⟨e,p,?_⟩
  intro v hv
  apply trial
  simp only [exchange,↓reduceIte]
  rcases mem_insert.mp hv with rfl | h
  · exact mem_inter.mpr ⟨mem_union_right _ hw,mem_insert_self ..⟩
  obtain ⟨diff,k⟩ := mem_erase.mp h
  exact mem_inter.mpr ⟨mem_union_left _ k,mem_insert_of_mem (mem_erase.mpr ⟨diff,(row _ k).1.1⟩)⟩

#print axioms Selected.active
end ThreeEdges.Support.Policy
