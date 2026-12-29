import HoleFork

/-! # An obstruction revived in one swap shares an old fixed vertex -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

variable {W T : Finset V} {q y h : V} {J : SimpleGraph V}

omit [Fintype V] in
private theorem second_contact (j : Witness G (t b) J T)
    (yt : y ∈ T) (cap : degIn G (t b) y = 5)
    (hh : h ∈ t b) (yh : G.Adj y h) (out : h ∉ T)
    (zh : z ∈ t b) (yz : G.Adj y z) (ne : z ≠ h) : z ∈ T := by
  classical
  by_contra no
  have le := card_le_card (show insert h (insert z (anchors G T y)) ⊆ anchors G (t b) y from
    insert_subset (mem_anchors.mpr ⟨hh,yh⟩) (insert_subset (mem_anchors.mpr ⟨zh,yz⟩)
      (filter_subset_filter _ j.sub)))
  rw [card_insert_of_notMem (by simp [ne.symm,mem_anchors,out]),
    card_insert_of_notMem (by simp [mem_anchors,no])] at le
  have lo := j.lower yt
  unfold degIn at lo cap
  omega

namespace Offer
variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (o : P.Offer G r K s b q W)
include m sel sink o

/-- If the old mate is absent from the new witness, that costs
one place both at the incoming vertex and at a third row member. -/
theorem fixed_overlap (j : Witness G (o.afterSwap q b) J T) (qt : q ∈ T) :
    ∃ v ∈ W ∩ fixed G s b, v ∈ T := by
  classical
  let t := o.afterSwap q
  have path := ReflTransGen.single (o.choose_spare m sel o.spare)
  have same := fixed_eq m sel sink path
  obtain ⟨d,next⟩ := o.move_data m sel
  have dom := o.ready.domain
  have st := dom.along m sel path
  have here (i) (ir : i ∈ o.row) (ne : i ≠ o.high) : i ∈ t b := by
    simp [t,afterSwap,exchange,ne,o.ready.here ir]
  have mh := here _ o.mrow o.ne.symm
  have mr := mem_union_left o.pool o.mrow
  have rm := st.release _ mr mh
  by_cases mt : o.mate ∈ T
  · obtain ⟨v,vk,e⟩ := touches_fixed m sel next j mt rm
    obtain ⟨vt,vf⟩ := mem_inter.mp vk
    have f := same.le vf
    have sat := (o.j.saturated (dom.cur.1.1.1 b).1 (m.degree_le _) o.second.1
      o.second.2.ge).2.2.1
    have vw := (mem_anchors.mp (sat.ge (mem_anchors.mpr ⟨(mem_filter.mp f).1,e⟩))).1
    exact ⟨v,mem_inter.mpr ⟨vw,f⟩,vt⟩
  have third : ∃ y ∈ o.row, y ≠ o.high ∧ y ≠ o.mate := by
    by_contra! no
    have k := card_le_card (show o.row ⊆ {o.high,o.mate} by
      intro v hv
      by_cases e : v = o.high
      · simp [e]
      simp [no v hv e])
    rw [card_pair o.ne] at k
    have := o.size
    omega
  obtain ⟨y,yr,yx,ym⟩ := third
  have yh := here _ yr yx
  have hy := mem_union_left o.pool yr
  have sees (i) (hi : i ∈ o.row) := dom.adjacent sel (mem_union_right _ o.spare)
    (mem_union_left _ hi) (fun e => o.away (e.symm ▸ o.ready.here hi))
  have five (v) (rv : Release G (t b) v) :=
    ((next.1.1.1 b).1.opposite (m.degree_le v) rv.1 rv.2).1
  have yt := second_contact j qt (five q (d.enters m next).1)
    mh (sees _ o.mrow) mt yh (sees _ yr) ym
  have ry := dom.release _ hy (o.ready.here yr)
  have yw := (d.all_contacts m ry.1
    (dom.adjacent sel (mem_union_left _ o.hrow) hy yx.symm)).1
  obtain ⟨v,vk,e⟩ := touches_fixed m sel dom.cur o.j yw ry
  have vf := same.ge (mem_inter.mp vk).2
  exact ⟨v,vk,second_contact j yt (five _ (st.release _ hy yh))
    mh (dom.adjacent sel hy mr ym) mt (mem_filter.mp vf).1 e
    (fun eq => (mem_filter.mp vf).2 (eq.symm ▸ rm))⟩

theorem revived_overlap (a : CoreAt G (o.afterSwap q) b A)
    (old : ¬ Disjoint A (P.holes G r K s b)) :
    ¬ Disjoint (W ∩ fixed G s b) A := by
  classical
  have path := ReflTransGen.single (o.choose_spare m sel o.spare)
  have same := fixed_eq m sel sink path
  obtain ⟨z,za,h⟩ := not_disjoint_iff.mp old
  have zf := a.sub za
  have no := Finset.disjoint_left.mp (a.clear m sel (sink_again sink path)) za
  obtain ⟨d,next⟩ := o.move_data m sel
  have zq : G.Adj z q := by
    by_contra miss
    have k := degree_plus_hole m sel sink path (same.le zf)
    rw [ite_eq_left h,ite_eq_right no] at k
    have e := d.step_degree m z
    rw [ite_eq_right miss] at e
    unfold afterSwap at k
    omega
  obtain ⟨U,sub,I,le,crit,_⟩ := exists_criticalOn a.bad
  have f : Witness G (o.afterSwap q b) I U :=
    ⟨sub.trans (union_subset sdiff_subset (a.sub.trans (filter_subset ..))),le,crit⟩
  have zu : z ∈ U := by
    by_contra out
    apply crit.bad
    apply colOn_of_subgraph (a.proper _ (erase_ssubset za)) _ (fun _ _ _ _ e => le e)
    intro i hi
    exact (mem_union.mp (sub hi)).elim (mem_union_left _) fun k =>
      mem_union_right _ (mem_erase.mpr ⟨fun eq => out (eq ▸ hi),k⟩)
  have qu := release_closed m next f zu zf (d.enters m next).1 zq
  obtain ⟨v,vk,vu⟩ := o.fixed_overlap m sel sink f qu
  exact not_disjoint_iff.mpr ⟨v,vk,(mem_union.mp (sub vu)).resolve_left
    (fun k => (mem_sdiff.mp k).2 (same.ge (mem_inter.mp vk).2))⟩

#print axioms revived_overlap
end Offer
end ThreeEdges.Support.Policy
