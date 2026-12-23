import ThreeTipsGallai

/-! A353 v2 XII §1. The hypothetical display at a witness high. -/

namespace BK9.V3.Partition.ThreeTips
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {H B P W Y C S : Finset V} {x y u : V}

structure Display (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (H B P W Y : Finset V) (x : V) : Prop where
  min : Reverse.Minimum G
  primary : Primary G H B
  fill : Filled H B
  w : Witness G H J W
  hx : x ∈ W
  high : 5 ≤ degIn J W x
  opp : P = anchors G B x
  triple : Tips.Triple G (insert x P) Y

namespace Display
variable (d : Display G J H B P W Y x)
include d

theorem sub : P ⊆ B := d.opp.symm ▸ filter_subset _ _
theorem four : G.IsNClique 4 P := d.opp.symm ▸
  (d.w.saturated d.primary (d.min.degree_le x) d.hx d.high).2.2.2
theorem xp : Completes G P x := by
  rw [d.opp]
  exact fun _ h => (mem_anchors.mp h).2

theorem tip (hy : y ∈ Y) : Completes G P y :=
  fun _ h => d.triple.join _ hy _ (mem_insert_of_mem h)

theorem tips : Y ⊆ W := by
  intro y hy
  exact d.w.tip_inside d.primary d.fill (d.min.degree_le x) d.hx d.high
    (d.opp ▸ d.tip hy) (d.triple.join _ hy _ (mem_insert_self ..))

theorem sat : anchors J W x = anchors G H x :=
  (d.w.saturated d.primary (d.min.degree_le x) d.hx d.high).2.2.1

theorem link (hy : y ∈ Y) : J.Adj y x := by
  have h : y ∈ anchors J W x := by
    rw [d.sat]
    exact mem_anchors.mpr ⟨d.w.sub (d.tips hy),(d.triple.join _ hy _ (mem_insert_self ..)).symm⟩
  exact (mem_anchors.mp h).2.symm

theorem rest : x ∈ W \ Y :=
  mem_sdiff.mpr ⟨d.hx,fun h => (d.link h).ne rfl⟩

theorem whole : P ∈ counted G B := by
  refine mem_counted.mpr ⟨d.sub,.node d.four ⟨_,d.triple.core,subset_insert ..⟩,?_⟩
  intro p hp v hv adj
  by_contra out
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Y.card by rw [d.triple.size];decide)
  have ex : 0 < degIn G (B \ P) p :=
    degIn_pos_iff.mpr ⟨v,mem_sdiff.mpr ⟨hv,out⟩,adj⟩
  have tip := d.tip hy
  rw [d.opp] at hp ex tip
  exact (d.link hy).ne (d.w.exit_unique d.primary d.fill d.min d.hx d.high hp ex tip)

theorem degrees (hy : y ∈ Y) :
    4 ≤ degIn J W y ∧ degIn J W y ≤ degIn G H y ∧
      degIn G H y + degIn G (B \ P) y ≤ 5 :=
  d.w.tip_degrees d.primary (d.min.degree_le y) (d.tips hy) d.sub d.four (d.tip hy)

theorem exterior (hu : u ∈ H \ Y) (ux : u ≠ x) :
    u ∉ insert x P ∪ Y := by
  obtain ⟨h,n⟩ := mem_sdiff.mp hu
  exact fun hit => disjoint_left.mp d.primary.disj h
    (d.sub ((mem_insert.mp ((mem_union.mp hit).resolve_right n)).resolve_left ux))

/-- F11 gives all 22 contacts, with no repetition even between
exterior contacts from two different tips. -/
theorem contacts :
    (∑ v ∈ insert x P ∪ Y, degIn G (univ \ (insert x P ∪ Y)) v) = 22 ∧
    (MuleLemmas.nb G (univ \ (insert x P ∪ Y)) (insert x P ∪ Y)).card = 22 ∧
    ∀ u ∈ H \ Y, u ≠ x → degIn G (insert x P ∪ Y) u ≤ 1 := by
  obtain ⟨num,ends,one⟩ := d.triple.twenty_two d.min.childMinimal
  exact ⟨num,ends,fun u hu ne => one u (d.exterior hu ne)⟩

theorem remainder (inc : W \ Y ⊆ S) (hc : C ∈ counted G S) :
    Remainder J W Y (C ∩ (W \ Y)) x := by
  have one (u) (hu : u ∈ C ∩ (W \ Y)) (ux : u ≠ x) :
      degIn G (insert x P) u + degIn G Y u ≤ 1 := by
    rw [← degIn_union d.triple.disj]
    exact d.contacts.2.2 _ (sdiff_subset_sdiff d.w.sub Subset.rfl (mem_inter.mp hu).2) ux
  have le (u) : degIn J Y u ≤ degIn G Y u :=
    card_le_card fun _ h => mem_anchors.mpr ⟨(mem_anchors.mp h).1,d.w.edges (mem_anchors.mp h).2⟩
  refine ⟨d.w.critical,inter_subset_right,d.tips,d.triple.size,
    (d.w.saturated d.primary (d.min.degree_le x) d.hx d.high).2.1,?_,?_,?_,?_⟩
  · intro u hu
    exact (card_le_card (d.w.anchors_le _)).trans (d.w.upper d.primary (d.min.degree_le _)
      (mem_sdiff.mp (mem_inter.mp hu).2).1)
  · intro u hu v hv e
    exact mem_inter.mpr ⟨(mem_counted.mp hc).2.2 _ (mem_inter.mp hu).1 _
      (inc hv) (d.w.edges e),hv⟩
  · intro u hu ux
    have := one u hu ux
    have := le u
    omega
  intro u hu e
  have := one u hu e.ne
  have := le u
  have pos : 0 < degIn G (insert x P) u :=
    degIn_pos_iff.mpr ⟨x,mem_insert_self ..,d.w.edges e⟩
  omega

theorem low_far (inc : W \ Y ⊆ S) (hc : C ∈ counted G S)
    (low : Y ⊆ lowPart J 4 W) : Disjoint C (W \ Y) := by
  by_contra hit
  have free : Free J W := by
    intro Q sub five
    exact d.primary.left _ (sub.trans d.w.sub)
      ⟨fun _ hu _ hv diff => d.w.edges (five.isClique hu hv diff),five.card_eq⟩
  obtain ⟨u,uc,uw⟩ := not_disjoint_iff.mp hit
  exact (d.remainder inc hc).impossible free low
    (fun _ h _ k e => d.triple.indep _ h _ k (d.w.edges e)) (mem_counted.mp hc).2.1
    d.w.edges inter_subset_left ⟨u,mem_inter.mpr ⟨uc,uw⟩⟩

end Display
end BK9.V3.Partition.ThreeTips
