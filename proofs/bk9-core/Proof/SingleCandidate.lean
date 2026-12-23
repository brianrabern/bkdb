import CandidatePositions

/-! # Occupancy and fixed rows in a single-mark occurrence, XV §2 -/

namespace BK9.V3.Slots.CandidatePositions
open Finset SimpleGraph HighLabels Displays.WitnessPlacement
open scoped Classical
variable {V N A : Type*} [DecidableEq V] {G J K : SimpleGraph V}
    [DecidableRel J.Adj] [DecidableRel K.Adj] {F : Restriction A N V}
    {S R T : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}
    {s : A} {n : N} {x h j u v : V}
    (q : CandidatePositions F s J S P) (p : ProtectedReduction J S P t m K R)
    (d : LowTriangle K R T h j) (eq : T ∩ protectedSet J S P = {x})
    (edge : J.Adj (m x) h) (hn : h ∈ F.family.pool n)
include q p d eq edge hn

theorem single_pool :
    F.family.occupancy n = 2 ∧
      ∀ u ∈ anchors J S h \ {m x}, ∀ k, u ∉ F.family.pool k := by
  have hx := mem_inter.mp (show x ∈ T ∩ protectedSet J S P by rw [eq]; simp)
  have xt := hx.1
  have mark := hx.2
  obtain ⟨dh,dj⟩ := p.tips d
  have mx : OffHigh J S P (m x) := (p.label _ mark).2
  obtain ⟨k,_,mk⟩ := q.moving mx
  have nk := q.same mx (p.sub d.hx) edge mk hn
  subst k
  have xj : J.Adj x j := by
    rcases p.split_tips q.lone d mark xt with e | e
    · exact e.1
    exact (p.moving_cannot_take_both mark dh dj d.ne d.missing edge e.2).elim
  have only : ∀ z ∈ T, z ∈ protectedSet J S P → z = x := by
    intro z zt zz
    have := mem_inter.mpr ⟨zt,zz⟩
    rw [eq] at this
    exact mem_singleton.mp this
  obtain ⟨u,_,v,vt,_,_,vo,_,mv,_⟩ := p.single_oriented q.lone d mark xt only xj
  have outer := p.family.terminal x mark
  have fixed := q.fixed_triangle p d vt vo
  have rest : anchors J (LowTriangle.rest S (t x) x (m x)) (m x) = {h,v} := by
    symm
    apply eq_of_subset_of_card_le
    · have hr := p.external mark dh.1 (fun e => d.x_out (e.symm ▸ xt)) (.inl rfl)
      have vr := p.external mark (mem_filter.mp (d.low vt)).1 (fun e => vo (e.symm ▸ mark)) (.inl rfl)
      exact insert_subset (mem_anchors.mpr ⟨hr,edge⟩) (singleton_subset_iff.mpr (mem_anchors.mpr ⟨vr,mv⟩))
    · rw [card_pair (d.first _ vt).ne]
      exact (outer.degrees p.original (p.bound _ outer.hx) (p.bound _ outer.hy)).2.2.2.1.le
  have just {w} (wn : w ∈ F.family.pool n) (wh : w ∈ F.H s) (ne : m x ≠ w) : w = h := by
    obtain ⟨ws,mw⟩ := q.touch mx mk (in_carrier wn) wh ne
    have wr : w ∈ LowTriangle.rest S (t x) x (m x) := by
      apply mem_sdiff.mpr
      refine ⟨ws,?_⟩
      simp only [mem_insert,not_or]
      exact ⟨fun e => outer.missing (e ▸ mw.symm),ne.symm,
        fun wt => q.fixed (p.label _ mark).1 (mem_insert_of_mem wt) wn⟩
    have mem := mem_anchors.mpr ⟨wr,mw⟩
    rw [rest,mem_insert,mem_singleton] at mem
    exact mem.resolve_right (fun e => fixed n (e ▸ wn))
  constructor
  · have card : F.family.occupied s n = {m x,h} := by
      ext w
      rw [mem_insert,mem_singleton]
      constructor
      · intro hw
        exact or_iff_not_imp_left.mpr fun diff => just (F.family.within s n hw) (mem_inter.mp hw).2 (Ne.symm diff)
      · rintro (rfl | rfl)
        · exact mem_inter.mpr ⟨mk,q.inside mx.1.1⟩
        · exact mem_inter.mpr ⟨hn,q.inside (p.sub dh.1)⟩
    rw [← F.family.size s n,card,card_pair edge.ne]
  · intro w hw k wk
    obtain ⟨hit,out⟩ := mem_sdiff.mp hw
    obtain ⟨ws,e⟩ := mem_anchors.mp hit
    have same := q.same (p.off dh) ws e hn wk
    subst k
    exact e.ne (just wk (q.inside ws) (Ne.symm (mt mem_singleton.mpr out))).symm

end BK9.V3.Slots.CandidatePositions
