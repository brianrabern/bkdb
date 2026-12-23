import Vacancy

/-! # The two ways to move a vacancy at a blocked side -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s : Sides V} {b : Bool} {x y : V} {Q : Finset V}

theorem touch (_h : Gap G s x) (d : Turn G (s b) x y)
    (sub : Q ⊆ insert x (s b)) (q : G.IsNClique 5 Q) : y ∈ Q := by
  by_contra out
  exact d.free Q (fun v hv => mem_erase.mpr ⟨fun e => out (e ▸ hv),sub hv⟩) q

/-- If insertion costs at most four, all permitted departures work.
Otherwise one departure works with both exchange ends tight. -/
theorem turns (m : Reverse.Minimum G) (h : Gap G s x)
    (sub : Q ⊆ insert x (s b)) (q : G.IsNClique 5 Q) :
    (∀ y ∈ Q.erase x, Permitted G Q y → Turn G (s b) x y) ∨
    ∃ y ∈ Q.erase x, Turn G (s b) x y ∧ Tight G (s (!b)) x ∧ Tight G (s (!b)) y := by
  have p := h.prim b
  have hole := h.hole b
  have old (v) (hv : v ∈ Q.erase x) : v ∈ s b :=
    (mem_insert.mp (sub (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
  have no : ¬ Free G (insert x (s b)) := fun f => f _ sub q
  have alt : (Unique G (insert x (s b)) Q ∧ cost G (insert x (s b)) ≤ cost G (s b) + 4) ∨
      ∃ v ∈ Q.erase x, Free G ((insert x (s b)).erase v) ∧
        cost G (insert x (s b)) = cost G (s b) + 5 ∧
        cost G (insert x (s b)) = cost G ((insert x (s b)).erase v) + 5 := by
    by_cases u : Unique G (insert x (s b)) Q
    · by_cases low : cost G (insert x (s b)) ≤ cost G (s b) + 4
      · exact .inl ⟨u,low⟩
      have big : cost G (insert x (s b)) = cost G (s b) + 5 := by
        have := p.activation_gain hole no
        have := p.hole_upper (m.degree_le x) hole
        omega
      obtain ⟨v,hv,eq⟩ := p.second_release hole (m.degree_le x) u big
      exact .inr ⟨v,hv,u.release (mem_erase.mp hv).2,big,eq⟩
    have other : ∃ A ⊆ insert x (s b), G.IsNClique 5 A ∧ Q ≠ A := by
      by_contra! bad
      exact u ⟨sub,q,fun A sa f => (bad A sa f).symm⟩
    obtain ⟨A,sa,f,ne⟩ := other
    have four := (multiple_six p.left (p.hole_upper (m.degree_le _) hole) sub sa q f ne).1
    obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset V).card < (Q ∩ A).card by rw [card_singleton,four]; decide)
    obtain ⟨next,big,eq,_⟩ := p.multiple_exchange hole m.degree_le sub sa q f ne hv
    exact .inr ⟨v,mem_erase.mpr ⟨fun e => out (mem_singleton.mpr e),(mem_inter.mp hv).1⟩,
      next.left,big,eq⟩
  rcases alt with ⟨u,low⟩ | ⟨v,hv,ok,big,eq⟩
  · left
    intro v hv perm
    have mem := (mem_erase.mp hv).2
    exact ⟨old v hv,no,u.release mem,(p.ordinary_exchange hole u low mem).1,
      fun A sa f => (u.only A sa f).symm ▸ perm⟩
  have vm := sub (mem_erase.mp hv).2
  obtain ⟨next,_,_,deg,_⟩ := p.five_release hole m.degree_le no vm ok eq.ge
  have new : Hole ((insert x (s b)).erase v) (s (!b)) v :=
    ⟨notMem_erase _ _,disjoint_left.mp p.disj (old v hv)⟩
  have back : ¬ Free G (insert v ((insert x (s b)).erase v)) := by rwa [insert_erase vm]
  have gain : cost G (insert v ((insert x (s b)).erase v)) =
      cost G ((insert x (s b)).erase v) + 5 := by rwa [insert_erase vm]
  refine .inr ⟨v,hv,⟨old v hv,no,ok,by omega,?_⟩,⟨_,p.flip,hole.flip,
    (p.nonordinary_opposite (m.degree_le _) hole no big).1.ge⟩,
    ⟨_,next.flip,new.flip,(next.nonordinary_opposite (m.degree_le _) new back gain).1.ge⟩⟩
  intro A sa f
  have hit : v ∈ A := by
    by_contra out
    exact ok A (fun z hz => mem_erase.mpr ⟨fun e => out (e ▸ hz),sa hz⟩) f
  exact p.permission m hole sa f big hit (mem_erase.mp hv).1.symm ok

/-- All but at most one of the four are permitted. -/
theorem three_of_five (m : Reverse.Minimum G) (q : G.IsNClique 5 Q)
    (hx : x ∈ Q) {S : Finset V} (use : ∀ y ∈ Q.erase x, Permitted G Q y → y ∈ S) :
    3 ≤ S.card := by
  have small : (Q.erase x \ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨a,out⟩ := mem_sdiff.mp hu
    obtain ⟨b,no⟩ := mem_sdiff.mp hv
    exact permission_unique m q (mem_of_mem_erase a) (mem_of_mem_erase b)
      (fun k => out (use _ a k)) (fun k => no (use _ b k))
  have := card_sdiff_add_card_inter (Q.erase x) S
  have := card_le_card (show Q.erase x ∩ S ⊆ S from inter_subset_right)
  simp only [card_erase_of_mem hx,q.card_eq] at *
  omega

theorem some_turn (m : Reverse.Minimum G) (h : Gap G s x)
    (no : ¬ Free G (insert x (s b))) : ∃ y, Turn G (s b) x y := by
  classical
  obtain ⟨Q,sub,f,hx⟩ := activation (h.prim b).left no
  rcases turns m h sub f with all | ⟨y,_,t,_⟩
  · have le := three_of_five m f hx (S := univ.filter (Turn G (s b) x))
      (fun y a k => mem_filter.mpr ⟨mem_univ _,all y a k⟩)
    obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) le)
    exact ⟨_,(mem_filter.mp hy).2⟩
  exact ⟨_,t⟩

#print axioms turns
end ThreeEdges.Support.Policy
