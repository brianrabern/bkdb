import BigProjection

/-! # IX §4. Every retained eight group needs an old low -/

namespace BK9.V3.Static.BigProjection
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] [DecidableRel H.Adj] {S C A B X Q : Finset V}
variable {P : Finset (Finset V)} {x y u v : V}
variable (p : BigProjection G S P C A B x H X)
include p

theorem added_le_one (q : Q ∈ eights P) (qx : Q ⊆ X) (vx : v ∈ X) :
    (anchors H Q v \ anchors G Q v).card ≤ 1 := by
  have ref (a) (ha : a ∈ anchors H Q v \ anchors G Q v) :
      a ∈ Q ∧ ((v = x ∧ a ∈ B) ∨ (a = x ∧ v ∈ B)) := by
    obtain ⟨k,no⟩ := mem_sdiff.mp ha
    obtain ⟨aq,e⟩ := mem_anchors.mp k
    exact ⟨aq,(p.star.edges _ vx _ (qx aq)).mp ⟨e,fun h => no (mem_anchors.mpr ⟨aq,h⟩)⟩⟩
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨aq,k⟩ := ref a ha
  obtain ⟨bq,l⟩ := ref b hb
  by_cases eq : v = x
  · have vb : v ∉ B := eq.symm ▸ p.star.out
    have ab := (k.resolve_right (fun t => vb t.2)).2
    have bb := (l.resolve_right (fun t => vb t.2)).2
    exact p.cycle.one_per_eight q (pair_touches p.b ab) (pair_touches p.b bb) aq bq
  · exact (k.resolve_left (fun h => eq h.1)).1.trans (l.resolve_left (fun h => eq h.1)).1.symm

theorem two_contacts (q : Q ∈ eights P) (qx : Q ⊆ X) (vx : v ∈ X) (vo : v ∉ Q)
    (two : 2 ≤ degIn H Q v) : degIn H Q v = 2 ∧ v ∈ highs G S ∧ ∃ u ∈ Q, G.Adj v u := by
  have one := p.cycle.data.single _ (mem_filter.mp q).1 (mem_filter.mp q).2 v
    (mem_sdiff.mpr ⟨p.sub.1 vx,vo⟩)
  have added := p.added_le_one q qx vx
  have rel := card_sdiff_add_card_inter (anchors H Q v) (anchors G Q v)
  have le := card_le_card (inter_subset_right (s₁ := anchors H Q v) (s₂ := anchors G Q v))
  unfold degIn at *
  have non := card_pos.mp (show 0 < (anchors H Q v \ anchors G Q v).card by omega)
  obtain ⟨a,ha⟩ := non
  obtain ⟨h,no⟩ := mem_sdiff.mp ha
  obtain ⟨aq,e⟩ := mem_anchors.mp h
  exact ⟨by omega,p.ends _ vx _ (qx aq) e (fun k => no (mem_anchors.mpr ⟨aq,k⟩)),
    degIn_pos_iff.mp (show 0 < (anchors G Q v).card by omega)⟩

theorem large_order (q : Q ∈ eights P) (qx : Q ⊆ X) : X.card ≠ 5 := by
  intro five
  obtain ⟨v,vx,vo⟩ := (ssubset_iff_of_subset qx).mp
    (ssubset_of_subset_of_ne qx (by intro eq;rw [← eq,(mem_filter.mp q).2] at five;omega))
  have le : Q.card ≤ degIn H Q v := card_le_card (fun u hu =>
    mem_anchors.mpr ⟨hu,p.critical.five_clique five v vx u (qx hu) (fun e => vo (e.symm ▸ hu))⟩)
  rw [(mem_filter.mp q).2] at le
  have := (p.two_contacts q qx vx vo (by omega)).1
  omega

omit [DecidableRel H.Adj] in
theorem low_needed (q : Q ∈ eights P) (qx : Q ⊆ X) :
    ∃ u ∈ Q, u ∈ lowPart G 4 S := by
  classical
  obtain ⟨qp,four⟩ := mem_filter.mp q
  have cl : CliqueOn H Q := fun u hu v hv ne =>
    p.intact (qx hu) (qx hv) (p.cycle.data.clique _ qp _ hu _ hv ne)
  have hit : ∃ v ∈ X, v ∉ Q ∧ 2 ≤ degIn H Q v := by
    have le := p.budget_le
    rcases Nat.eq_zero_or_pos (budget H X) with z | pos
    · rcases p.ore.zero_contacts qx cl four z (p.large_order q qx) with
        ⟨v,hv,out,_,k⟩ | ⟨v,_,_,⟨hv,out,_,k⟩,_⟩
      · exact ⟨v,hv,out,by omega⟩
      · exact ⟨v,hv,out,k⟩
    · rcases p.ore.one_contacts qx cl four (by omega) with
        ⟨v,hv,out,_,k⟩ | ⟨v,hv,out,_,k⟩
      · exact ⟨v,hv,out,k⟩
      · exact ⟨v,hv,out,by omega⟩
  obtain ⟨v,vx,vo,k⟩ := hit
  obtain ⟨_,hi,u,uq,e⟩ := p.two_contacts q qx vx vo k
  refine ⟨u,uq,(p.cycle.data.high_or_low (p.sub.1 (qx uq))).resolve_left ?_⟩
  intro high
  have vg := p.cycle.data.separate u high v hi e.symm
  rw [p.cycle.data.group_eq qp uq] at vg
  exact vo vg

end BK9.V3.Static.BigProjection
