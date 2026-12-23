import RestorePairs

/-! # If a low seeing three paired highs in N is a mark -/

namespace BK9.V3
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {J K : SimpleGraph V}
    [DecidableRel J.Adj] [DecidableRel K.Adj]
    {S R : Finset V} {t : V → Finset V} {m : V → V} {P : Finset (Finset V)}
    {a b c x y u v z : V}

theorem SeesThree.of_mem (su : SeesThree K R u a b c)
    (hz : z ∈ ({a,b,c} : Finset V)) : PairedHigh K R z ∧ K.Adj u z := by
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨su.ha,su.ua⟩
  · exact ⟨su.hb,su.ub⟩
  · exact ⟨su.hc,su.uc⟩

theorem SeesThree.only (su : SeesThree K R u a b c)
    (hu : u ∈ lowPart K 4 R) (hv : v ∈ lowPart K 4 R) (uv : K.Adj u v)
    (zr : z ∈ R) (uz : K.Adj u z) : z = v ∨ z ∈ ({a,b,c} : Finset V) := by
  have sub : ({a,b,c} : Finset V) ⊆ anchors K R u := by
    intro i hi
    exact mem_anchors.mpr ⟨(su.of_mem hi).1.1.1,(su.of_mem hi).2⟩
  have out : v ∉ ({a,b,c} : Finset V) := by
    intro m
    have := (su.of_mem m).1.1.2
    have := (mem_filter.mp hv).2
    omega
  have eq : insert v ({a,b,c} : Finset V) = anchors K R u := by
    apply eq_of_subset_of_card_le (insert_subset (mem_anchors.mpr ⟨(mem_filter.mp hv).1,uv⟩) sub)
    rw [card_insert_of_notMem out,card_eq_three.mpr ⟨a,b,c,su.ab,su.ac,su.bc,rfl⟩]
    exact (mem_filter.mp hu).2.le
  exact mem_insert.mp (eq.symm ▸ (mem_anchors.mpr ⟨zr,uz⟩ : z ∈ anchors K R u))

namespace ProtectedReduction
variable (p : ProtectedReduction J S P t m K R)
include p

theorem marked_three (lone : LoneHighContact J S P)
    (su : SeesThree K R u a b c) (hu : u ∈ lowPart K 4 R)
    (hv : v ∈ lowPart K 4 R) (uv : K.Adj u v)
    (mark : u ∈ protectedSet J S P) :
    v ∉ protectedSet J S P ∧ J.Adj u v ∧
      ∃ x y, OffHigh J S P x ∧ OffHigh J S P y ∧ J.Adj u x ∧ J.Adj x y := by
  let Z := protectedSet J S P
  let C := tipContacts J Z m R u
  have two : C.card = 2 := (p.two_two mark).1
  have classified {w} (hw : w ∈ C) : w = v ∨ w ∈ ({a,b,c} : Finset V) := by
    have hit : w ∈ anchors K R u := by
      rw [p.mark_contacts mark]
      exact mem_union_left _ hw
    exact su.only hu hv uv (mem_anchors.mp hit).1 (mem_anchors.mp hit).2
  have off {w} (hw : w ∈ C) (ne : w ≠ v) :
      HighAt K R w ∧ J.Adj u w ∧ ∃ y, OffHigh J S P y ∧ J.Adj w y := by
    obtain ⟨⟨high,y,hy,e⟩,_⟩ := su.of_mem ((classified hw).resolve_left ne)
    have no := (p.high_iff.mp high).2.1
    exact ⟨high,(mem_filter.mp hw).2.resolve_right (fun m => no m.1),y,
      p.off hy,(p.restore_high high hy).mp e⟩
  have choose : ∃ x ∈ C, x ≠ v := by
    by_contra! all
    have le : C.card ≤ 1 := card_le_one.mpr (fun _ hi _ hj => (all _ hi).trans (all _ hj).symm)
    omega
  obtain ⟨x,xC,xv⟩ := choose
  obtain ⟨xh,ux,y,yh,xy⟩ := off xC xv
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (C.erase x).card by rw [card_erase_of_mem xC,two]; decide)
  obtain ⟨rx,rc⟩ := mem_erase.mp hr
  have alone := lone _ mark x
  have eq : r = v := by
    by_contra ne
    obtain ⟨rh,ur,_⟩ := off rc ne
    exact rx (alone _ (p.off xh).1 (p.off xh).2 (p.off rh).1 ux ur).symm
  subst r
  obtain ⟨_,w,vw,uw⟩ := mem_tipContacts.mp rc
  have no : v ∉ protectedSet J S P := by
    intro vz
    have wh := p.tip_high vz vw
    have same := alone _ (p.off xh).1 (p.off xh).2 wh ux uw
    exact rx (p.family.mark_unique (p.family.stays vz)
      ((p.support _).mp xh.1).2 vw (.inl same.symm))
  have eq := vw.resolve_right (fun k => no k.1)
  exact ⟨no,eq ▸ uw,x,y,p.off xh,yh,ux,xy⟩

end ProtectedReduction
end BK9.V3
