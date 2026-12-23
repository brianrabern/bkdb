import PairedRow

/-! # Two excess contacts have three common neighbours -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {U B : Finset V} {p : ℕ}

/-- The same argument reads either kind of domain at any position. -/
theorem Domain.support (a : P.Domain G r K b D U s) (sel : P.Selected G r K)
    (m : Reverse.Minimum G) (xu : x ∈ U) :
    x ∈ D ∧ (∀ v ∈ D, v ≠ x → G.Adj x v) ∧
      (x ∈ s b → D = carrier G (anchors G (s (!b)) x)) := by
  have ref : P.has G r (!b) D ∧ x ∈ D := by
    rcases a.roster with ⟨_,n⟩ | ⟨_,_,h,all⟩
    · exact name_spec (n x xu)
    exact ⟨h,(all _ xu).2.2⟩
  have cs := a.cur.1.1
  obtain ⟨f,id⟩ := (With.transfer ⟨sel.best.1,rfl⟩ cs ref.1).occupants (cs.1 b).1.right
  have eq (xs : x ∈ s b) : D = carrier G (anchors G (s (!b)) x) := by
    rw [← (a.release _ xu xs).identify m cs.1 f (id.ge ref.2),id]
  refine ⟨ref.2,?_,eq⟩
  rcases (cs.1 b).2 x with xs | xs
  · rw [eq xs]
    exact release_sees m sel cs (a.release _ xu xs)
  exact fun _ h => f.sees (mem_inter.mpr ⟨ref.2,xs⟩) (id.ge h)

/-- In a domain of size 2p-1, any two sets of more than p contacts
overlap in at least three places. At p=2 all such sets are identical. -/
theorem excess_bound (m : Reverse.Minimum G) (sub : U ⊆ D)
    (all : ∀ v ∈ U, ∀ z ∈ D, z ≠ v → G.Adj v z)
    (size : U.card + 1 = 2*p) (large : p + 4 ≤ D.card) (cap : D.card ≤ 8)
    (dis : Disjoint D B) (bad : ∀ z ∈ B, p < degIn G U z) :
    D.card + B.card ≤ 8 := by
  rw [← card_union_of_disjoint dis]
  have bound (F : Finset V) (inc : F ⊆ U) (three : 3 ≤ F.card)
      (hits : ∀ z ∈ B, F ⊆ anchors G U z) : (D ∪ B).card ≤ 8 := by
    apply BK9.F.Parts.small m (inc.trans (sub.trans subset_union_left)) three
    intro v h z k ne
    rcases mem_union.mp k with a | a
    · exact all v (inc h) z a ne
    exact (mem_anchors.mp (hits z a h)).2.symm
  by_cases empty : B = ∅
  · simpa [empty] using cap
  obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp empty
  have one := bad x hx
  unfold degIn at one
  have ax : anchors G U x ⊆ U := filter_subset ..
  have le := card_le_card ax
  by_cases low : p ≤ 2
  · apply bound U Subset.rfl (by omega)
    intro v hv
    have h := bad v hv
    unfold degIn at h
    exact (eq_of_subset_of_card_le (show anchors G U v ⊆ U from filter_subset ..) (by omega)).ge
  have small : D.card + 1 ≤ 8 := by
    rw [← card_insert_of_notMem (Finset.disjoint_right.mp dis hx)]
    apply BK9.F.Parts.small m (ax.trans (sub.trans (subset_insert ..))) (by omega)
    intro v h z k ne
    rcases mem_insert.mp k with rfl | a
    · exact (mem_anchors.mp h).2.symm
    exact all v (ax h) z a ne
  suffices B.card ≤ 1 by rw [card_union_of_disjoint dis]; omega
  by_contra! many
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp many
  let F := anchors G U v ∩ anchors G U w
  have inc : F ⊆ U := inter_subset_left.trans (filter_subset ..)
  have three : 3 ≤ F.card := by
    have a := bad v hv
    have b := bad w hw
    unfold degIn at a b
    have h := card_union_add_card_inter (anchors G U v) (anchors G U w)
    have l := card_le_card (union_subset (show anchors G U v ⊆ U from filter_subset ..)
      (show anchors G U w ⊆ U from filter_subset ..))
    unfold F
    omega
  have two : (insert v (insert w D)).card ≤ 8 := by
    apply BK9.F.Parts.small m (inc.trans (sub.trans
      ((subset_insert w D).trans (subset_insert ..)))) three
    intro u h z k diff
    rcases mem_insert.mp k with rfl | a
    · exact (mem_anchors.mp (mem_inter.mp h).1).2.symm
    rcases mem_insert.mp a with rfl | a
    · exact (mem_anchors.mp (mem_inter.mp h).2).2.symm
    exact all u (inc h) z a diff
  rw [card_insert_of_notMem (by simp [ne,Finset.disjoint_right.mp dis hv]),
    card_insert_of_notMem (Finset.disjoint_right.mp dis hw)] at two
  omega

/-- This applies at every position where x is here. No witness and
no hypothesis about later trials is needed. -/
theorem Domain.qualify (a : P.Domain G r K b D U s) (sel : P.Selected G r K)
    (m : Reverse.Minimum G) (size : U.card + 1 = 2*p) (large : p + 4 ≤ D.card)
    (xu : x ∈ U) (xs : x ∈ s b) :
    ∃ v ∈ fixed G s b, ∃ w ∈ fixed G s b, v ≠ w ∧ G.Adj x v ∧ G.Adj x w ∧
      v ∉ D ∧ w ∉ D ∧ degIn G U v ≤ p ∧ degIn G U w ≤ p := by
  classical
  let A := anchors G (s b) x
  let Q := anchors G (s (!b)) x
  have c := a.cur.1.1.1
  have rx := a.release _ xu xs
  have q := rx.face m c
  have support := a.support sel m xu
  have eq : D = carrier G Q := support.2.2 xs
  have five : A.card = 5 := ((c b).1.opposite (m.degree_le _) xs rx.2).1
  have cap : D.card ≤ 8 := by rw [eq]; exact (q.size m).2
  have dis : Disjoint (A ∩ D) (insert x Q) := by
    apply Finset.disjoint_left.mpr
    intro v h k
    obtain ⟨vs,e⟩ := mem_anchors.mp (mem_inter.mp h).1
    exact Finset.disjoint_left.mp (c b).1.disj vs (q.sub ((mem_insert.mp k).resolve_left e.ne.symm))
  have le := card_le_card (union_subset (inter_subset_right (s₁ := A))
    (insert_subset support.1 ((contained G Q).trans eq.ge)))
  rw [card_union_of_disjoint dis,card_insert_of_notMem
    (show x ∉ Q from fun h => (mem_anchors.mp h).2.ne rfl),q.four.card_eq] at le
  let B := (A \ D).filter fun z => p < degIn G U z
  have bound := excess_bound m (U := U) (D := D) (B := B)
    (fun _ h => (a.support sel m h).1) (fun _ h => (a.support sel m h).2.1)
    size large cap (Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp (mem_filter.mp k).1).2 h)
    (fun _ h => (mem_filter.mp h).2)
  have many : 1 < ((A \ D) \ B).card := by
    rw [card_sdiff_of_subset (show B ⊆ A \ D from filter_subset ..)]
    have := card_sdiff_add_card_inter A D
    omega
  have good (v) (h : v ∈ (A \ D) \ B) :
      v ∈ fixed G s b ∧ G.Adj x v ∧ v ∉ D ∧ degIn G U v ≤ p := by
    obtain ⟨k,no⟩ := mem_sdiff.mp h
    obtain ⟨va,out⟩ := mem_sdiff.mp k
    obtain ⟨vs,e⟩ := mem_anchors.mp va
    refine ⟨mem_filter.mpr ⟨vs,?_⟩,e,out,le_of_not_gt (fun h => no (mem_filter.mpr ⟨k,h⟩))⟩
    intro rv
    apply out
    rw [eq]
    unfold Q
    rw [sel.separated.common s a.cur b x v rx rv e]
    exact mem_carrier.mpr (.inr fun _ l => (mem_anchors.mp l).2)
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp many
  obtain ⟨vf,ev,ov,lv⟩ := good v hv
  obtain ⟨wf,ew,ow,lw⟩ := good w hw
  exact ⟨v,vf,w,wf,ne,ev,ew,ov,ow,lv,lw⟩

#print axioms excess_bound
#print axioms Domain.qualify
end ThreeEdges.Support.Policy
