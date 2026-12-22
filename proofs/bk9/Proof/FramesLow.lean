import FramesPair

/-! # XIV §4. Low exterior neighbours and the selective initiation test -/

namespace BK9.V3.Partition
open Finset HighLabels Direct
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D A B Q R : Finset V}
  {x y z u v a b i w : V} {p q : Position V}
  {K : SimpleGraph V} [DecidableRel K.Adj] {t : V → Finset V} {f : V → V}

namespace FrameTip
variable (h : FrameTip G J p q D W A x y w)
include h

theorem high_of_no_low (no : ¬ ∃ v ∈ h.frame.E x, v ∈ lowPart J 4 W)
    (hv : v ∈ h.frame.E x) : HighAt J W v := by
  have inW := (h.outer_low hv).1
  have := h.descent.cap _ inW
  have := h.full.critical.min_degree inW
  have low : degIn J W v ≠ 4 := fun e => no ⟨v,hv,mem_filter.mpr ⟨inW,e⟩⟩
  exact ⟨inW,by omega⟩

theorem has_low (one : ∀ u, HighAt J W u → J.Adj x u →
    ∀ v, HighAt J W v → J.Adj x v → u = v) :
    ∃ v ∈ h.frame.E x, v ∈ lowPart J 4 W := by
  by_contra no
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (h.frame.E x).card by
    rw [h.frame.pair x h.frame.tip];decide)
  exact ne (one a (h.high_of_no_low no ha) (h.outer_low ha).2
    b (h.high_of_no_low no hb) (h.outer_low hb).2)

theorem low_of_twin (e : EdgeTwin G q x z) : ∃ v ∈ h.frame.E x, v ∈ lowPart J 4 W := by
  obtain ⟨_,_,s,_,d,out⟩ := e
  have twin := d.twins h.min out
  have unique (u) (hi : HighAt J W u) (hu : J.Adj x u) : u = s := by
    have ne : u ≠ z := by
      intro eq
      exact disjoint_left.mp h.stable.primary.disj (mem_anchors.mp d.wp).1 (eq ▸ h.full.sub hi.1)
    have hit := (twin.2 u hu.ne.symm ne).mp (h.full.edges hu)
    have same := h.hits_four (h.high_hits hi) d.wp hit.symm
    apply Or.resolve_left (d.exact_right h.min _) hu.ne.symm
    rw [same]
    exact fun _ h => (mem_anchors.mp h).2
  exact h.has_low (fun u i j v k l => (unique u i j).trans (unique v k l).symm)

theorem wing_low (hi : HighAt J W v) (g : Wing h.frame v) :
    ∃ u ∈ h.frame.E x, u ∈ lowPart J 4 W := h.low_of_twin (h.wing_twin hi g)

theorem low_or_start (decl : Declared G q D) :
    (∃ u ∈ h.frame.E x, u ∈ lowPart J 4 W) ∨ GroupStart G p q D x := by
  by_cases low : ∃ u ∈ h.frame.E x, u ∈ lowPart J 4 W
  · exact .inl low
  have selective : Selective G q x (insert x A) := by
    right
    intro u hu out
    obtain ⟨own,e⟩ := mem_anchors.mp hu
    have hi := h.high_of_no_low low (v := u) (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨own,out⟩,e⟩)
    exact .inr (.inr ⟨_,filter_subset ..,(h.high_hits hi).four h.min h.stable.primary.flip,
      mem_completions.mp (mem_highGroup ..)⟩)
  obtain ⟨i,lab⟩ := h.record
  have c := h.marked lab
  have k := h.high
  cases c.classify h.min h.stable.flip.toGood h.chosen with
  | transfer u d ur => exact (h.stable.flip.no_transfer h.min c d ur).elim
  | paired only one =>
    exact .inr (.single one w ⟨h.tied,decl,⟨J,W,h.descent.witness,k.1,_,
      .single k.2.ge lab c.xr only one selective⟩,rfl⟩)
  | two v d _ =>
    have one : Sole G (anchors G q.B x) x :=
      ⟨h.paired.xp,fun _ hit => d.unique_left h.min hit⟩
    exact .inr (.single one w ⟨h.tied,decl,⟨J,W,h.descent.witness,k.1,_,
      .double k.2.ge lab c.xr d⟩,rfl⟩)
  | edge u d out _ =>
    exact .inl (h.low_of_twin (z := w) ⟨i,_,u,lab,d,out⟩)

theorem adjacent_low (g : FrameTip G J p q D W B b z a) (decl : Declared G q D)
    (sep : StartSeparation G p q D) (adj : J.Adj x b) :
    (∃ u ∈ h.frame.E x, u ∈ lowPart J 4 W) ∨
    (∃ u ∈ g.frame.E b, u ∈ lowPart J 4 W) := by
  rcases h.low_or_start decl with low | st
  · exact .inl low
  rcases g.low_or_start decl with low | st'
  · exact .inr low
  have same := sep _ _ st st' (h.full.edges adj)
  exact .inl (h.low_of_twin (h.same_node g.high adj.ne.symm same).1)

theorem moving_low (decl : Declared G q D) (sep : StartSeparation G p q D)
    (hi : OffHigh J W (protectedFours q J W) v) (e : J.Adj x v) :
    ∃ u ∈ h.frame.E x, u ∈ lowPart J 4 W := by
  obtain ⟨_,s⟩ := h.descent.witness.typeU_groups h.min h.tied decl
  have uniq (u) (hi2 : HighAt J W u) (k : J.Adj x u) :=
    s.lone_contact sep x h.on_label v u hi.1 hi.2 hi2 e k
  exact h.has_low (fun _ i a _ j b => (uniq _ i a).symm.trans (uniq _ j b))

theorem isolated_low (decl : Declared G q D) (sep : StartSeparation G p q D)
    (apart : ∀ u ∈ protectedSet J W (protectedFours q J W), ¬ J.Adj x u) :
    ∃ u ∈ h.frame.E x, u ∈ lowPart J 4 W := by
  by_contra no
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (h.frame.E x).card by
    rw [h.frame.pair x h.frame.tip];decide)
  have e := (h.outer_low hv).2
  have hi := h.high_of_no_low no hv
  exact no (h.moving_low decl sep ⟨hi,fun Q hq vq =>
    apart v (mem_protected.mpr ⟨hi,Q,hq,vq⟩) e⟩ e)

end FrameTip
end BK9.V3.Partition
