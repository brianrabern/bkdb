import FreeComponent
import GroupColour

/-! # X §3. All groups full of highs, potential two -/

namespace BK9.V3.Static
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C A B X Q : Finset V} {P : Finset (Finset V)} {u v : V}

theorem FreeComponent.two_charge (p : FreeComponent G S P C)
    (m : Static G S P) (t : (smallHighs G S P).card = 0)
    (s : (sevenHighs G S P).card < 2) (pot : potential G S = 2) :
    2 ≤ weight G S P C := by
  have ne : weight G S P C ≠ 0 := fun zero =>
    (cycle_data m t p.comp (p.regular_iff.mpr zero) p.free).no_cycle pot s
  have := p.even
  omega

omit [Finite V] in
theorem row_repeats {c : V → ℕ} {D : Finset V} (low : D ⊆ lowPart G 4 S)
    (two : degIn G (highs G S) v = 2) {a : ℕ}
    (same : ∀ w ∈ anchors G (highs G S) v, c w = a) :
    ¬ Set.InjOn c ↑(anchors G (S \ D) v) := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp
    (show 1 < (anchors G (highs G S) v).card by change 1 < degIn G (highs G S) v;omega)
  have sub : anchors G (highs G S) v ⊆ anchors G (S \ D) v := by
    apply filter_subset_filter
    intro z hz
    exact mem_sdiff.mpr ⟨(mem_filter.mp hz).1,fun k =>
      disjoint_left.mp StaticCore.high_low hz (low k)⟩
  exact fun inj => ne (inj (sub hx) (sub hy) ((same x hx).trans (same y hy).symm))

omit [Finite V] in
theorem avoid_pair {D : Finset V} (sub : B ⊆ D) (out : u ∈ D) (miss : u ∉ B)
    (cap : ∀ v ∈ A, degIn G D v ≤ 2) (hit : ∀ v ∈ A, G.Adj v u)
    (many : A.card < B.card) (H : Finset V) :
    ∃ v ∈ B, Disjoint A (anchors G H v) := by
  have le : crossing G B A ≤ A.card := by
    have one (v) (hv : v ∈ A) : degIn G B v ≤ 1 := by
      have := degIn_mono (G := G) (subset_erase.mpr ⟨sub,miss⟩) v
      have := degIn_erase_lt (G := G) out (hit v hv)
      have := cap v hv
      omega
    simpa [crossing] using sum_le_sum one
  by_contra no
  have pos (v) (hv : v ∈ B) : 1 ≤ degIn G A v := by
    obtain ⟨w,ha,hw⟩ := not_disjoint_iff.mp (show ¬ Disjoint A (anchors G H v) from
      fun dis => no ⟨v,hv,dis⟩)
    exact degIn_pos_iff.mpr ⟨w,ha,(mem_anchors.mp hw).2⟩
  have gt : B.card ≤ crossing G A B := by simpa [crossing] using sum_le_sum pos
  rw [crossing_comm] at gt
  omega

namespace Full
variable (m : Full G S P) (pot : potential G S = 2)
include m pot

theorem spends (p : Component G (lowPart G 4 S) C) : 2 ≤ weight G S P C :=
  (m.of_component p).two_charge m.toStatic m.zeros.2 (by rw [m.zeros.1];decide) pot

theorem cover_two (a : Component G (lowPart G 4 S) A) (b : Component G (lowPart G 4 S) B)
    (ne : A ≠ B) (p : Component G (lowPart G 4 S) C) : C = A ∨ C = B := by
  by_contra! no
  have d := a.disjoint b ne
  have e : Disjoint C (A ∪ B) := disjoint_union_right.mpr
    ⟨p.disjoint a no.1,p.disjoint b no.2⟩
  have le := (weight_mono (union_subset p.sub (union_subset a.sub b.sub))).trans
    ((weight_mono (filter_subset ..)).trans m.bounds.2.2)
  rw [weight_union e,weight_union d] at le
  have := m.spends pot a
  have := m.spends pot b
  have := m.spends pot p
  omega

theorem cut_vertex (p : Component G (lowPart G 4 S) C) : ¬ TwoConnOn G C := by
  intro conn
  have := m.spends pot p
  obtain zero | ⟨size,four⟩ := (m.of_component p).two_cases conn
  · omega
  have all : lowPart G 4 S = C := by
    refine Subset.antisymm ?_ p.sub
    intro v hv
    by_contra no
    obtain ⟨D,d,vd⟩ := component_exists G hv
    have ne : D ≠ C := fun eq => no (eq ▸ vd)
    have le := (weight_mono (union_subset d.sub p.sub)).trans
      ((weight_mono (filter_subset ..)).trans m.bounds.2.2)
    rw [weight_union (d.disjoint p ne)] at le
    have := m.spends pot d
    omega
  have diff := m.difference
  rw [all,size] at diff
  have count := m.count
  rw [m.none] at count
  by_cases eq : (eights P).card = 0 <;> omega

theorem many_rows (p : Component G (lowPart G 4 S) C) :
    4 ≤ (C.filter fun v => degIn G (highs G S) v = 2).card := by
  refine ((m.of_component p).rows (m.cut_vertex pot p)).trans (card_le_card ?_)
  intro v hv
  obtain ⟨vc,zero⟩ := mem_filter.mp hv
  have lo := p.sub vc
  have h := m.low_charge lo
  rw [zero,ungrouped_receipts (m.free ▸ lo)] at h
  exact mem_filter.mpr ⟨vc,h⟩

theorem impossible_two : False := by
  have nonempty : (lowPart G 4 S).Nonempty := by
    have := m.difference
    exact card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := nonempty
  obtain ⟨C,p,_⟩ := component_exists G hv
  obtain ⟨u,hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (m.many_rows pot p))
  obtain ⟨uc,two⟩ := mem_filter.mp hu
  let A := anchors G (highs G S) u
  have free : u ∈ ungrouped S P := m.free ▸ p.sub uc
  have sub : A ⊆ S \ ungrouped S P := fun _ ha => m.high_position (mem_anchors.mp ha).1
  have select : ∃ B ⊆ S \ ungrouped S P, Disjoint A B ∧ Set.InjOn (group P) ↑B ∧
      ∀ D, Component G (lowPart G 4 S) D → D ≠ C →
        ∃ w ∈ D, degIn G (highs G S) w = 2 ∧ anchors G (highs G S) w = B := by
    by_cases other : ∃ D, Component G (lowPart G 4 S) D ∧ D ≠ C
    · obtain ⟨D,d,ne⟩ := other
      let R := D.filter fun w => degIn G (highs G S) w = 2
      have many : A.card < R.card := by
        change degIn G (highs G S) u < _
        exact two ▸ lt_of_lt_of_le (by decide : 2 < 4) (m.many_rows pot d)
      have miss : u ∉ R := fun h =>
        disjoint_right.mp (d.disjoint p ne) uc (mem_filter.mp h).1
      have cap (w) (hw : w ∈ A) : degIn G (lowPart G 4 S) w ≤ 2 :=
        m.free.symm ▸ m.position_cap w (sub hw)
      obtain ⟨w,hw,dis⟩ := avoid_pair (G := G) (B := R) (fun _ h => d.sub (mem_filter.mp h).1) (p.sub uc)
        miss cap (fun _ ha => (mem_anchors.mp ha).2.symm) many (highs G S)
      obtain ⟨wd,t⟩ := mem_filter.mp hw
      refine ⟨_,fun _ h => m.high_position (mem_anchors.mp h).1,dis,
        m.different (m.free ▸ d.sub wd),?_⟩
      intro E e ne'
      have eq := (m.cover_two pot d p ne e).resolve_right ne'
      exact ⟨w,eq.symm ▸ wd,t,rfl⟩
    exact ⟨∅,empty_subset _,disjoint_empty_right _,by simp,
      fun D d ne => False.elim (other ⟨D,d,ne⟩)⟩
  obtain ⟨B,b,dis,ib,other⟩ := select
  obtain ⟨c,col,a0,b1⟩ := m.prescribe_two sub b dis (m.different free) ib
  apply m.critical.bad
  apply (m.colour_high (col.restrict (fun _ h => m.high_position h))).extend_repeats Subset.rfl
  intro z hz
  obtain ⟨D,d,zd⟩ := component_exists G hz
  by_cases eq : D = C
  · subst D
    exact ⟨u,p.sub uc,row_repeats Subset.rfl two a0,Reach.mono (p.conn _ zd _ uc) p.sub⟩
  obtain ⟨w,wd,tw,eq⟩ := other D d eq
  exact ⟨w,d.sub wd,row_repeats Subset.rfl tw (by rw [eq];exact b1 : ∀ y ∈ anchors G (highs G S) w,
    c y = 1),Reach.mono (d.conn _ zd _ wd) d.sub⟩

end Full
end BK9.V3.Static
