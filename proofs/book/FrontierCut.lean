import TwoNeutral

/-! # The cut beyond the union of two witnesses -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w q : V} {J F I : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] [DecidableRel I.Adj]
    {W T B Y S A C : Finset V} {K : Holds V}

/-- Charge only edges leaving the entire old support. All of T except
w is present, including the part not in B. -/
theorem beyond_cut (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
    (now : (P.chosen G r).current K p)
    (sink : Sink (P.Move G r K b) t) (walk : ReflTransGen (P.Move G r K b) t p)
    (j : Witness G (p b) I Y) (stay : T.erase w ⊆ p b) (sub : B ⊆ T)
    (block : ∀ v ∈ B ∩ Y, ¬ G.Adj w v)
    (part : C ⊆ Y) (out : Disjoint T C) :
    crossing I (B ∩ Y) C ≤ exits G t b T B := by
  classical
  have same := fixed_eq m sel sink walk
  have pay (v) (vc : v ∈ B ∩ Y) :
      degIn I C v ≤ if v ∉ fixed G t b then degIn G (t b \ T) v else 0 := by
    obtain ⟨vb,vy⟩ := mem_inter.mp vc
    have kept {u} (h : u ∈ anchors G T v) : u ∈ p b :=
      stay (mem_erase.mpr ⟨fun e => block _ vc (e ▸ (mem_anchors.mp h).2.symm),(mem_anchors.mp h).1⟩)
    have add : (anchors G T v ∪ anchors I C v).card = degIn G T v + degIn I C v :=
      card_union_of_disjoint (out.mono (filter_subset ..) (filter_subset ..))
    have incl : anchors I C v ⊆ anchors G Y v := fun _ h =>
      mem_anchors.mpr ⟨part (mem_anchors.mp h).1,j.edges (mem_anchors.mp h).2⟩
    split
    next no =>
      have rt : Release G (t b) v := by_contra fun bad => no (mem_filter.mpr ⟨f.sub (sub vb),bad⟩)
      have rp : Release G (p b) v := by_contra fun bad => no (same.le (mem_filter.mpr ⟨j.sub vy,bad⟩))
      have le : (anchors G T v ∪ anchors I C v).card ≤ degIn G (p b) v :=
        card_le_card (union_subset (fun _ h => mem_anchors.mpr ⟨kept h,(mem_anchors.mp h).2⟩)
          (incl.trans (filter_subset_filter _ j.sub)))
      have total := degIn_union (G := G) (disjoint_sdiff (s := T) (t := t b)) v
      rw [union_sdiff_of_subset f.sub] at total
      have := ((cur.1.1.1 b).1.opposite (m.degree_le _) rt.1 rt.2).1
      have := ((now.1.1.1 b).1.opposite (m.degree_le _) rp.1 rp.2).1
      omega
    next no =>
      have fix := not_not.mp no
      have keep : anchors G T v ⊆ anchors G Y v := by
        intro u uh
        obtain ⟨ut,vu⟩ := mem_anchors.mp uh
        exact mem_anchors.mpr ⟨fixed_keeps m sel cur now walk f j (sub vb) vy (same.ge fix)
          (kept uh) (.inl ut) vu,vu⟩
      have le : (anchors G T v ∪ anchors I C v).card ≤ degIn G Y v :=
        card_le_card (union_subset keep incl)
      have lim := fixed_low m now.1.1.1 j vy (same.ge fix)
      have four : degIn G Y v = 4 := by unfold degIn; rw [← lim.2]; exact lim.1
      have := f.lower (sub vb)
      omega
  have upper := sum_le_sum pay
  rw [← sum_filter] at upper
  unfold exits
  rw [crossing_comm I,crossing_comm G (B \ _)]
  exact upper.trans (sum_le_sum_of_subset_of_nonneg (fun _ h => mem_sdiff.mpr
    ⟨(mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩) (fun _ _ _ => Nat.zero_le _))

omit [Fintype V] [DecidableRel G.Adj] in
theorem contact_includes (j : Witness G (p b) I Y)
    (hit : (A ∩ Y).Nonempty)
    (few : crossing I (A ∩ Y) ((Y \ A).erase q) ≤ 3)
    (col : ColOn G A 4) :
    q ∈ Y := by
  have sub : A ∩ Y ⊂ Y := ⟨inter_subset_right,fun h => j.critical.bad
    (colOn_of_subgraph col (h.trans inter_subset_left) (fun _ _ _ _ e => j.edges e))⟩
  have qy : q ∈ Y := by
    by_contra no
    rw [erase_eq_of_notMem (fun h => no (mem_sdiff.mp h).1)] at few
    have lo := j.critical.cut_sdiff sub hit
    rw [show Y \ (A ∩ Y) = Y \ A by ext; simp] at lo
    omega
  exact qy

omit [Fintype V] in
theorem beyond_split (j : Witness G (p b) I Y)
    (cap : ∀ i ∈ Y, degIn I Y i ≤ 5) (qy : q ∈ Y)
    (hit : (A ∩ Y).Nonempty) (out : q ∉ A) (small : degIn G A q ≤ 3) :
    2 ≤ crossing I (A ∩ Y) ((Y \ A).erase q) := by
  have pos : ((Y \ A).erase q).Nonempty := by
    by_contra! empty
    have le : anchors I Y q ⊆ anchors G A q := by
      intro i hi
      obtain ⟨iy,e⟩ := mem_anchors.mp hi
      refine mem_anchors.mpr ⟨?_,j.edges e⟩
      by_contra no
      have k := mem_erase.mpr ⟨e.ne.symm,mem_sdiff.mpr ⟨iy,no⟩⟩
      rw [empty] at k
      exact notMem_empty _ k
    exact (by decide : ¬ 4 ≤ 3) ((j.critical.min_degree qy).trans ((card_le_card le).trans small))
  refine j.critical.erase_cut qy (cap _ qy) ?_ ?_ hit pos
  · ext v
    by_cases e : v = q
    · simp [e,out]
    simp [e]; tauto
  · exact (disjoint_sdiff.mono_left inter_subset_left).mono_right (erase_subset ..)

#print axioms beyond_cut
end ThreeEdges.Support.Policy
