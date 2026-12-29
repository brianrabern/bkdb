import ReplaySpare

/-! # The first rival contact with the exterior -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r t p : Sides V} {b : Bool}
    {w : V} {F I : SimpleGraph V}
    [DecidableRel F.Adj] [DecidableRel I.Adj] {T B Y S : Finset V} {K : Holds V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
include m sel cur f

/-- Count at common vertices. A fixed vertex keeps each witness
neighbour still present. A release has five places in either position.
In both cases all neighbours still in B have to be paid for. -/
theorem rival_cut (now : (P.chosen G r).current K p)
    (sink : Sink (P.Move G r K b) t) (walk : ReflTransGen (P.Move G r K b) t p)
    (j : Witness G (p b) I Y) (stay : B ⊆ p b) (sub : B ⊆ T)
    (cover : T = insert w S ∪ B) (block : ∀ v ∈ B ∩ Y, ¬ G.Adj w v)
    (col : ColOn G B 4) (hit : ¬ Disjoint B Y) :
    4 ≤ crossing G S B + exits G t b T B := by
  classical
  let C := Y \ (B ∩ Y)
  have proper : B ∩ Y ⊂ Y := by
    refine ⟨inter_subset_right,fun h => j.critical.bad ?_⟩
    exact colOn_of_subgraph col (h.trans inter_subset_left) (fun _ _ _ _ e => j.edges e)
  have lo := j.critical.cut_sdiff proper (not_disjoint_iff_nonempty_inter.mp hit)
  have same := fixed_eq m sel sink walk
  have pay (v) (vc : v ∈ B ∩ Y) :
      degIn I C v ≤ degIn G S v + if v ∉ fixed G t b then degIn G (t b \ T) v else 0 := by
    obtain ⟨vb,vy⟩ := mem_inter.mp vc
    have add : (anchors G B v ∪ anchors I C v).card = degIn G B v + degIn I C v := by
      apply card_union_of_disjoint
      refine disjoint_left.mpr ?_
      intro u uh us
      have uc := (mem_anchors.mp us).1
      exact (mem_sdiff.mp uc).2 (mem_inter.mpr ⟨(mem_anchors.mp uh).1,(mem_sdiff.mp uc).1⟩)
    have incl : anchors I C v ⊆ anchors G Y v := fun _ h =>
      mem_anchors.mpr ⟨(mem_sdiff.mp (mem_anchors.mp h).1).1,j.edges (mem_anchors.mp h).2⟩
    have bound : degIn G T v ≤ degIn G B v + degIn G S v := by
      apply le_trans _ (card_union_le (anchors G B v) (anchors G S v))
      apply card_le_card
      intro u h
      obtain ⟨ut,vu⟩ := mem_anchors.mp h
      rcases mem_union.mp (cover.le ut) with k|k
      · exact mem_union_right _ (mem_anchors.mpr ⟨(mem_insert.mp k).resolve_left
          (fun e => block _ vc (e ▸ vu.symm)),vu⟩)
      exact mem_union_left _ (mem_anchors.mpr ⟨k,vu⟩)
    split
    next no =>
      have rt : Release G (t b) v := by_contra fun bad => no (mem_filter.mpr ⟨f.sub (sub vb),bad⟩)
      have rp : Release G (p b) v := by_contra fun bad => no (same.le (mem_filter.mpr ⟨j.sub vy,bad⟩))
      have le : (anchors G B v ∪ anchors I C v).card ≤ degIn G (p b) v :=
        card_le_card (union_subset (filter_subset_filter _ stay) (incl.trans (filter_subset_filter _ j.sub)))
      have total := degIn_union (G := G) (disjoint_sdiff (s := T) (t := t b)) v
      rw [union_sdiff_of_subset f.sub] at total
      have := ((cur.1.1.1 b).1.opposite (m.degree_le _) rt.1 rt.2).1
      have := ((now.1.1.1 b).1.opposite (m.degree_le _) rp.1 rp.2).1
      omega
    next no =>
      have fix := not_not.mp no
      have keep : anchors G B v ⊆ anchors G Y v := by
        intro u uh
        obtain ⟨ub,vu⟩ := mem_anchors.mp uh
        exact mem_anchors.mpr ⟨fixed_keeps m sel cur now walk f j (sub vb) vy (same.ge fix)
          (stay ub) (.inl (sub ub)) vu,vu⟩
      have le : (anchors G B v ∪ anchors I C v).card ≤ degIn G Y v :=
        card_le_card (union_subset keep incl)
      have lim := fixed_low m now.1.1.1 j vy (same.ge fix)
      have four : degIn G Y v = 4 := by unfold degIn; rw [← lim.2]; exact lim.1
      have := f.lower (sub vb)
      omega
  have upper := sum_le_sum pay
  rw [sum_add_distrib,← sum_filter] at upper
  unfold exits
  rw [crossing_comm I] at lo
  rw [crossing_comm G (B \ _)]
  exact lo.trans (upper.trans (Nat.add_le_add
    (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => Nat.zero_le _))
    (sum_le_sum_of_subset_of_nonneg (fun _ h => mem_sdiff.mpr
      ⟨(mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩) (fun _ _ _ => Nat.zero_le _))))

#print axioms rival_cut
end ThreeEdges.Support.Policy
