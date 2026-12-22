import ProjectionOutside

/-! # IX §4. A two-edge projection behind a cut of at least eight -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] [DecidableRel H.Adj] {S C A B X Q : Finset V}
variable {P : Finset (Finset V)} {x y u v : V}

omit [Finite V] in
theorem TwoProjection.two (p : TwoProjection G S P C A B x H X) : removed H G X = 2 :=
  p.star.number.trans (p.cycle.pair_size p.b)

structure BigProjection (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (C A B : Finset V) (x : V) (H : SimpleGraph V)
    (X : Finset V) : Prop extends TwoProjection G S P C A B x H X where
  large : 8 ≤ cut G S X

namespace BigProjection
variable (p : BigProjection G S P C A B x H X)
include p

theorem counts :
    FiveOreOn H X ∧ cut G S X = 8 ∧ internal G S P X + weight G S P X = 2 ∧
      removed G H X = 0 ∧ localHighs G S X = localLows G S X + 3 :=
  p.toProjection.two_bounds p.cycle.data.toStaticCore p.two p.large

omit [DecidableRel H.Adj] in
theorem small : internal G S P X + weight G S P X = 2 := by
  classical
  exact p.counts.2.2.1

omit [DecidableRel H.Adj] in
theorem ore : FiveOreOn H X := by
  classical
  exact p.counts.1

omit [DecidableRel H.Adj] in
theorem intact (hu : u ∈ X) (hv : v ∈ X) (e : G.Adj u v) : H.Adj u v := by
  classical
  exact no_removed p.counts.2.2.2.1 hu hv e

omit [DecidableRel H.Adj] in
theorem whole (q : Q ∈ eights P) (hit : (X ∩ Q).Nonempty) : Q ⊆ X := by
  by_contra no
  have qp := (mem_filter.mp q).1
  have sub : X ∩ Q ⊆ X ∩ highs G S := by
    intro u hu
    obtain ⟨ux,uq⟩ := mem_inter.mp hu
    refine mem_inter.mpr ⟨ux,(p.cycle.data.high_or_low (p.sub.1 ux)).resolve_right ?_⟩
    intro lo
    apply no
    intro v vq
    by_cases ne : u = v
    · exact ne ▸ ux
    exact p.toProjection.closed _ (mem_inter.mpr ⟨ux,lo⟩) _ (p.cycle.data.support Q qp vq)
      (p.cycle.data.clique Q qp u uq v vq ne)
  have loss (u) (hu : u ∈ X ∩ Q) :
      (Q \ X).card ≤ degIn G (group P u \ X) u := by
    obtain ⟨ux,uq⟩ := mem_inter.mp hu
    rw [p.cycle.data.group_eq qp uq]
    apply card_le_card
    intro v hv
    obtain ⟨vq,out⟩ := mem_sdiff.mp hv
    exact mem_anchors.mpr ⟨hv,p.cycle.data.clique Q qp u uq v vq (fun e => out (e ▸ ux))⟩
  have n := card_sdiff_add_card_inter Q X
  rw [inter_comm Q X,(mem_filter.mp q).2] at n
  have lo := card_pos.mpr hit
  have hi := card_pos.mpr (sdiff_nonempty.mpr no)
  have cost := (sum_le_sum loss).trans (sum_le_sum_of_subset sub)
  rw [sum_const,smul_eq_mul] at cost
  have h : internal G S P X ≤ 2 := by have := p.small;omega
  unfold internal at h
  have lim : (X ∩ Q).card ≤ 3 := by omega
  interval_cases k : (X ∩ Q).card <;> omega

omit [Finite V] in
theorem one_extra (hx : v ∈ X) : degIn H X v - 5 ≤ if v = x then 1 else 0 := by
  have cap := p.cycle.data.cap _ (p.sub.1 hx)
  have add := degIn_union (G := G) (disjoint_sdiff (s := X) (t := S)) v
  rw [union_sdiff_of_subset p.sub.1] at add
  have lost (hit : v ∈ touching G (S \ C) C) : 1 ≤ degIn G (S \ X) v := by
    obtain ⟨_,u,hc,e⟩ := mem_touching.mp hit
    exact degIn_pos_iff.mpr ⟨u,mem_sdiff.mpr ⟨p.cycle.sub hc,
      disjoint_left.mp p.disjoint_cycle hc⟩,e⟩
  by_cases vx : v = x
  · subst v
    have sub : anchors H X x ⊆ anchors G X x ∪ B := by
      intro u hu
      obtain ⟨ux,e⟩ := mem_anchors.mp hu
      by_cases old : G.Adj x u
      · exact mem_union_left _ (mem_anchors.mpr ⟨ux,old⟩)
      · have k := (p.star.edges _ hx _ ux).mp ⟨e,old⟩
        exact mem_union_right _ (k.resolve_right (fun h => e.ne h.1.symm)).2
    have le := (card_le_card sub).trans (card_union_le ..)
    rw [p.cycle.pair_size p.b] at le
    change degIn H X x ≤ degIn G X x + 2 at le
    have := lost p.tx
    rw [ite_eq_left rfl]
    omega
  rw [ite_eq_right vx]
  by_cases vb : v ∈ B
  · have sub : anchors H X v ⊆ insert x (anchors G X v) := by
      intro u hu
      obtain ⟨ux,e⟩ := mem_anchors.mp hu
      by_cases old : G.Adj v u
      · exact mem_insert_of_mem (mem_anchors.mpr ⟨ux,old⟩)
      · exact mem_insert.mpr (.inl (((p.star.edges _ hx _ ux).mp ⟨e,old⟩).resolve_left
          (fun k => vx k.1)).1)
    have le : degIn H X v ≤ degIn G X v + 1 := (card_le_card sub).trans (card_insert_le ..)
    have := lost (pair_touches p.b vb)
    omega
  · have le : degIn H X v ≤ degIn G X v := by
      apply card_le_card
      intro u hu
      obtain ⟨ux,e⟩ := mem_anchors.mp hu
      refine mem_anchors.mpr ⟨ux,?_⟩
      by_contra no
      exact ((p.star.edges _ hx _ ux).mp ⟨e,no⟩).elim (fun k => vx k.1) (fun k => vb k.2)
    omega

omit [Finite V] in
theorem budget_le : budget H X ≤ 1 := by
  have h := sum_le_sum (fun u hu => p.one_extra (v := u) hu)
  rw [sum_ite_eq',ite_eq_left p.star.center] at h
  exact h

end BigProjection
end BK9.V3.Static
