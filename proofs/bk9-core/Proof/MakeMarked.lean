import MarkedFour

/-! # Recovering the marked layout on the actual parent witness -/

namespace BK9.V3.ProtectedReduction
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {J K : SimpleGraph V}
    [DecidableRel J.Adj] [DecidableRel K.Adj]
    {S R U : Finset V} {P : Finset (Finset V)}
    {t : V → Finset V} {m : V → V} {i x z : V}
    (p : ProtectedReduction J S P t m K R)
include p

theorem layout (size : R.card = 9) (one : protectedSet J S P = {i})
    (d : LowTriangle K R U x z) (clear : Disjoint U (protectedSet J S P))
    (yx : J.Adj (m i) x) :
    ∃ a b c, MarkedLayout J S P U (t i) i (m i) x z a b c := by
  let Z := protectedSet J S P
  let L := LowTriangle.rest R U x z
  have hi : i ∈ Z := by change i ∈ protectedSet J S P; rw [one]; simp
  have il : i ∈ L := p.marks_in_four d clear hi
  obtain ⟨hx,hz⟩ := p.tips d
  have f := p.family.terminal i hi
  have xi := (p.lifts.edge _ d.hx _ (p.marks hi)).mpr
    ⟨_,_,.inl rfl,.inr ⟨hi,rfl⟩,yx.symm⟩
  have low := d.low_four p.critical size
  have sub : tipContacts J Z m R i ⊆ L.erase i := by
    intro u hu
    have hit : u ∈ anchors K R i := by
      rw [p.mark_contacts hi]
      exact mem_union_left _ hu
    have nx : u ≠ x := by
      intro eq
      subst u
      exact Finset.disjoint_left.mp (p.separate hi) hu
        (mem_tipContacts.mpr ⟨d.hx,_,.inl rfl,yx⟩)
    exact d.neighbor_in_four p.critical il xi (mem_anchors.mp hit).1 (mem_anchors.mp hit).2 nx
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (p.two_two hi).1
  have count : (L.erase i).card = 3 := by rw [card_erase_of_mem il,show L.card = 4 from low.1]
  have aa : a ∈ tipContacts J Z m R i := by rw [eq]; simp
  have bb : b ∈ tipContacts J Z m R i := by rw [eq]; simp
  obtain ⟨c,hc,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (tipContacts J Z m R i).card < (L.erase i).card by rw [(p.two_two hi).1,count]; decide)
  have ac : a ≠ c := fun e => out (e ▸ aa)
  have bc : b ≠ c := fun e => out (e ▸ bb)
  have rows : L.erase i = {a,b,c} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset (sub aa) (insert_subset (sub bb)
      (singleton_subset_iff.mpr hc)))
    rw [card_eq_three.mpr ⟨_,_,_,ab,ac,bc,rfl⟩,count]
  have res {u} (hu : u ∈ L.erase i) : u ∈ R ∧ u ∉ Z := by
    refine ⟨(mem_sdiff.mp (mem_erase.mp hu).2).1,?_⟩
    change u ∉ protectedSet J S P
    rw [one,mem_singleton]
    exact (mem_erase.mp hu).1
  have contact {u} (hu : u ∈ tipContacts J Z m R i) : J.Adj i u :=
    (mem_filter.mp hu).2.resolve_right fun k => (res (sub hu)).2 k.1
  have yc : J.Adj (m i) c := by
    have e := low.2.1 _ il _ (mem_erase.mp hc).2 (mem_erase.mp hc).1.symm
    rcases p.unmarked_link hi (res hc).1 (res hc).2 e with k | k
    · exact (out (mem_tipContacts.mpr ⟨(res hc).1,_,.inl rfl,k.1⟩)).elim
    · exact k.1
  have outside {u} (hu : u ∈ R) : u ≠ m i ∧ u ∉ t i := ((p.support _).mp hu).2 _ hi
  have subL : ({a,b,c} : Finset V) ⊆ L.erase i := rows.symm.subset
  have ys : m i ∉ U := by
    intro hit
    exact (outside (mem_filter.mp (d.low hit)).1).1 rfl
  have xc : x ≠ c := fun e => (mem_sdiff.mp (mem_erase.mp hc).2).2
    (mem_insert.mpr (.inl e.symm))
  refine ⟨a,b,c,p.restore d clear,f,(p.label _ hi).1,p.off hx,p.off hz,p.mate_off hi,
    ab,ac,bc,?_,?_,?_,?_,?_,yx.symm,(outside d.hy).1.symm,⟨(outside d.hx).2,ys⟩,?_⟩
  · intro u hu
    exact p.restore_low (d.four_contacts p.critical size p.cap (mem_erase.mp (subL hu)).2).1
      (res (subL hu)).2
  · intro u hu v hv ne
    have ru := res (subL hu)
    have rv := res (subL hv)
    exact (p.unmarked ru.1 rv.1 ru.2 rv.2).mp
      (low.2.1 _ (mem_erase.mp (subL hu)).2 _ (mem_erase.mp (subL hv)).2 ne)
  · intro u hu
    refine ⟨(outside (res (subL hu)).1).2,fun h => ?_⟩
    exact (mem_sdiff.mp (mem_erase.mp (subL hu)).2).2
      (mem_insert_of_mem (mem_insert_of_mem h))
  · exact high_contacts_eq (mem_protected.mp hi).1 f.size
      (fun _ h => ⟨(mem_filter.mp (f.low h)).1,f.first _ h⟩) (contact aa) (contact bb)
      (p.sub (res (sub aa)).1) (p.sub (res (sub bb)).1)
      (outside (res (sub aa)).1).2 (outside (res (sub bb)).1).2 ab
  · exact high_contacts_eq (p.mate_off hi).1 f.size
      (fun _ h => ⟨(mem_filter.mp (f.low h)).1,f.second _ h⟩) yx yc
      (p.sub d.hx) (p.sub (res hc).1) (outside d.hx).2 (outside (res hc).1).2 xc
  · have lift {u h} (hu : u ∈ L.erase i) (high : HighAt K R h) (adj : K.Adj h u) :
        J.Adj h u := ((p.restore_tip (res hu).1 (res hu).2 high).mp adj.symm).symm
    rcases d.remaining_rows p.critical p.cap size il xi rows ab ac bc with
      ⟨e,g,k⟩ | ⟨e,g,k⟩ | ⟨e,g,k⟩
    · exact .inl ⟨lift hc hx e,lift (sub aa) hz g,lift (sub bb) hz k⟩
    · exact .inr (.inl ⟨lift (sub aa) hx e,lift (sub bb) hz g,lift hc hz k⟩)
    · exact .inr (.inr ⟨lift (sub bb) hx e,lift hc hz g,lift (sub aa) hz k⟩)

end BK9.V3.ProtectedReduction
