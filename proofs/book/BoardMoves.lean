import SinkRows

/-! # Exclusion and independent updates of the decorated groups -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {U L : Finset V} {t : Sides V}

namespace Ready
variable (a : P.Ready G r K s b R D T) (m : Reverse.Minimum G) (sel : P.Selected G r K)
include a m sel

theorem excludes (hw : w ∈ T) (out : z ∉ D) (edge : G.Adj w z)
    (few : degIn G (R ∪ T) z ≤ R.card)
    (j : Witness G (s b) J W) : z ∉ W := by
  intro zw
  have sub : insert w R ⊆ anchors G (R ∪ T) z := by
    refine insert_subset (mem_anchors.mpr ⟨mem_union_right _ hw,edge.symm⟩) ?_
    intro v hv
    have h := mem_union_left T hv
    have ne : z ≠ v := fun e => out (e.symm ▸ (a.domain.support sel m h).1)
    have tr := a.domain.trial m sel h (a.here hv) (mem_union_right _ hw) (a.away hw)
    exact mem_anchors.mpr ⟨h,(tr.sees m sel j zw ne edge).symm⟩
  have le := (card_le_card sub).trans few
  rw [card_insert_of_notMem (fun h =>
    Finset.disjoint_left.mp (a.domain.cur.1.1.1 b).1.disj (a.here h) (a.away hw))] at le
  omega

theorem not_reserved : ¬ P.Reserved G s b J W R := by
  rintro ⟨x,y,id,_,no,_⟩
  have h : x ∈ R := by simp [id]
  have k := mem_union_left T h
  apply no
  rcases a.domain.roster with ⟨pl,n⟩ | ⟨_,_,_,all⟩
  · exact .inl ((mobile_iff m sel.best a.domain.cur.1.1
      (a.domain.release _ k (a.here h))).mpr ⟨pl x k,D,n x k⟩).1
  exact .inr (all x k).1

/-- A shared place on the far side forces the two opposite fours
to agree. A shared place here reads both carriers itself. -/
theorem separate (d : P.Ready G r K s b U E L) (ne : D ≠ E) :
    Disjoint (R ∪ T) (U ∪ L) := by
  have face {A B F : Finset V} (p : P.Ready G r K s b A F B) :
      ∃ x, Release G (s b) x ∧ F = carrier G (anchors G (s (!b)) x) := by
    obtain ⟨x,h⟩ := card_pos.mp (show 0 < A.card by rw [← p.size]; omega)
    exact ⟨x,p.domain.release _ (mem_union_left _ h) (p.here h),
      (p.domain.support sel m (mem_union_left _ h)).2.2 (p.here h)⟩
  apply Finset.disjoint_left.mpr
  intro v h k
  have left := a.domain.support sel m h
  have right := d.domain.support sel m k
  have cs := a.domain.cur.1.1.1
  apply ne
  rcases (cs b).2 v with vs | vs
  · exact (left.2.2 vs).trans (right.2.2 vs).symm
  obtain ⟨x,rx,dx⟩ := face a
  obtain ⟨y,ry,ey⟩ := face d
  have q := rx.face m cs
  have f := ry.face m cs
  have eq := rigid m.degree_le (cs b).1 rx f.sub f.four (not_disjoint_iff.mpr
    ⟨v,(f.read (cs b).1.right).le (mem_inter.mpr ⟨ey.le right.1,vs⟩),
      (q.read (cs b).1.right).le (mem_inter.mpr ⟨dx.le left.1,vs⟩)⟩)
  rw [dx,ey,eq]

theorem turn (hx : x ∈ R) (hw : w ∈ T)
    (move : P.Move G r K b s (exchange s b x w)) :
    P.Ready G r K (exchange s b x w) b (insert w (R.erase x)) D (insert x (T.erase w)) ∧
      insert w (R.erase x) ∪ insert x (T.erase w) = R ∪ T := by
  have dis := (a.domain.cur.1.1.1 b).1.disj.mono a.here a.away
  have eq : insert w (R.erase x) ∪ insert x (T.erase w) = R ∪ T := by
    ext v
    simp only [mem_union,mem_insert,mem_erase]
    grind
  have far : (!b) ≠ b := by cases b <;> decide
  have count : (insert w (R.erase x)).card = R.card := by
    rw [card_insert_of_notMem (fun h => Finset.disjoint_right.mp dis hw (mem_of_mem_erase h)),
      card_erase_add_one hx]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,eq⟩
  · rw [eq]
    exact a.domain.along m sel (.single move)
  · simp only [exchange,↓reduceIte]
    exact insert_subset_insert _ (erase_subset_erase _ a.here)
  · simp only [exchange,ite_eq_right far]
    exact insert_subset_insert _ (erase_subset_erase _ a.away)
  · rw [count,card_insert_of_notMem (fun h => Finset.disjoint_left.mp dis hx (mem_of_mem_erase h)),
      card_erase_add_one hw,a.size]
  rw [count]
  exact a.width

theorem untouched (move : P.Move G r K b s (exchange s b x w))
    (out : x ∉ R) (far : w ∉ T) : P.Ready G r K (exchange s b x w) b R D T := by
  refine ⟨a.domain.along m sel (.single move),?_,?_,a.size,a.width⟩
  · simp only [exchange,↓reduceIte]
    exact fun _ h => mem_insert_of_mem (mem_erase.mpr ⟨fun e => out (e ▸ h),a.here h⟩)
  have diff : (!b) ≠ b := by cases b <;> decide
  simp only [exchange,ite_eq_right diff]
  exact fun _ h => mem_insert_of_mem (mem_erase.mpr ⟨fun e => far (e ▸ h),a.away h⟩)

#print axioms excludes
#print axioms not_reserved
#print axioms separate
#print axioms turn
#print axioms untouched
end Ready
end ThreeEdges.Support.Policy
