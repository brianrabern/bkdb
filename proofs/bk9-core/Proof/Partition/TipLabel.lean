import Partition.TipFives

/-! # A353 v2 VI §4. A tip with two core rows on H passes the transfer test -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] {u b y x : V} {F H B : Finset V}
  {p q : Position V}

theorem tip_label_apart (m : Reverse.Minimum G) (d : Tips.Display G F b y)
    (size : F.card = 5) (small : ¬ Large G b) (two : (F ∩ H).card = 2)
    {R : Finset V} {z : V} (label : Recorded G H R z) (br : b ∈ R) :
    Disjoint F R := by
  by_contra meet
  obtain ⟨u,uf,ur⟩ := not_disjoint_iff.mp meet
  have sub := tip_five m d size small (label.four.insert label.record)
    (mem_insert_of_mem br) uf (mem_insert_of_mem ur)
  have inc : R.erase b ⊆ F ∩ H := by
    intro v hv
    obtain ⟨ne,vr⟩ := mem_erase.mp hv
    exact mem_inter.mpr ⟨(mem_insert.mp (sub (mem_insert_of_mem vr))).resolve_left ne,
      label.sub vr⟩
  have le := card_le_card inc
  rw [card_erase_of_mem br,label.four.card_eq,two] at le
  omega

theorem tip_eligible (m : Reverse.Minimum G) (d : Tips.Display G F b y)
    (size : F.card = 5) (small : ¬ Large G b) (two : (F ∩ q.H).card = 2)
    (well : Well G q.H q.right) : Off q.right b ∨ 5 ≤ degIn G q.H b := by
  by_cases off : Off q.right b
  · exact .inl off
  unfold Off at off
  push Not at off
  obtain ⟨i,R,z,lab,br⟩ := off
  have label := well.label _ _ _ lab
  have dis := tip_label_apart m d size small two label br
  have inc : (F ∩ q.H) ∪ R.erase b ⊆ anchors G q.H b := by
    refine union_subset (fun _ hv => mem_anchors.mpr
      ⟨(mem_inter.mp hv).2,d.left _ (mem_inter.mp hv).1⟩) ?_
    intro v hv
    obtain ⟨ne,vr⟩ := mem_erase.mp hv
    exact mem_anchors.mpr ⟨label.sub vr,label.four.isClique br vr ne.symm⟩
  have le := card_le_card inc
  rw [card_union_of_disjoint (dis.mono inter_subset_left (erase_subset _ _)),two,
    card_erase_of_mem br,label.four.card_eq] at le
  exact .inr le

variable [DecidableRel J.Adj] {W : Finset V}

/-- With the indicated saturation and a second completion, the opposite
four has no exits, and forms a counted component of its own. -/
theorem Witness.isolated (w : Witness G H J W) (h : Primary G H B) (fill : Filled H B)
    (m : Reverse.Minimum G) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (other : Completes G (anchors G B x) u) (diff : u ≠ x) :
    anchors G B x ∈ counted G B := by
  have four := (w.saturated h (m.degree_le _) hx high).2.2.2
  refine mem_counted.mpr ⟨filter_subset _ _,.node four
    ⟨_,four.insert other,subset_insert _ _⟩,?_⟩
  intro v hv z zb e
  by_contra out
  have exit : 0 < degIn G (B \ anchors G B x) v :=
    card_pos.mpr ⟨z,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨zb,out⟩,e⟩⟩
  exact diff (w.exit_unique h fill m hx high hv exit other)

/-- The transfer test at a tip needs only two of its three contacts in
the isolated four. -/
theorem Witness.no_partial (w : Witness G q.H J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (hb : b ∈ W) (eligible : Off q.right b ∨ 5 ≤ degIn G q.H b)
    (count : F ∈ counted G q.B) (four : G.IsNClique 4 F)
    (miss : ¬ Completes G F b) (many : 2 ≤ degIn G F b) : False := by
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp many
  obtain ⟨uf,bu⟩ := mem_anchors.mp hu
  obtain ⟨vf,bv⟩ := mem_anchors.mp hv
  exact w.transfer m t hb eligible
    (partial_counted count (Subset.refl _) four uf bu miss)
    (partial_counted count (Subset.refl _) four vf bv miss) ne ⟨F,count,uf⟩

end BK9.V3.Partition
