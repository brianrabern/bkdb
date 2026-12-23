import LowSwap
import ContactSlack

/-! # X §2. Combining surplus rows and requests for three colours -/

namespace BK9.V3
open Finset SimpleGraph Static GallaiForest Requests
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C A B D Q : Finset V} {P : Finset (Finset V)} {u v : V} {c : V → ℕ}

theorem StaticCore.outside (m : StaticCore G S P) : S \ lowPart G 4 S = highs G S := by
  apply Subset.antisymm
  · exact fun _ hv => (m.high_or_low (mem_sdiff.mp hv).1).resolve_right (mem_sdiff.mp hv).2
  exact fun _ hv => mem_sdiff.mpr ⟨(mem_filter.mp hv).1,disjoint_left.mp StaticCore.high_low hv⟩

theorem StaticCore.edge_degree (m : StaticCore G S P) (sub : A ⊆ S \ ungrouped S P)
    (Q : Finset V) : edgeDegree A (group P) Q ≤ 4 := by
  by_cases q : Q ∈ P
  · refine le_trans (card_le_card ?_) (m.size Q q)
    intro u hu
    obtain ⟨h,e⟩ := mem_filter.mp hu
    exact e ▸ (m.on_group (sub h)).2
  have eq : (A.filter fun u => group P u = Q) = ∅ :=
    filter_eq_empty_iff.mpr (fun _ hu e => q (e ▸ (m.on_group (sub hu)).1))
  rw [edgeDegree,eq,card_empty]
  omega

namespace Static

theorem Component.triple (p : Component G D C) (low : D ⊆ lowPart G 4 S)
    (two : ∀ v ∈ C, degIn G C v = 2) (col : FourOn G (S \ D) c)
    (many : 3 ≤ ((touching G (S \ D) C).image c).card) : ListCol G C (residual G S D c) := by
  have deg (v) (hv : v ∈ C) : degIn G C v ≤ (residual G S D c v).card := by
    rw [p.degree hv]
    exact residual_degree low c v (p.sub hv)
  by_contra no
  obtain ⟨W,w⟩ := lists_equal (two_regular p.conn two) p.nonempty deg no
  obtain ⟨u,hu⟩ := p.nonempty
  have size : W.card = 2 := (w u hu).2.symm.trans (two u hu)
  have ws : W ⊆ range 4 := by
    rw [← (w u hu).1]
    exact sdiff_subset
  have sub : (touching G (S \ D) C).image c ⊆ range 4 \ W := by
    apply image_subset_iff.mpr
    intro v hv
    obtain ⟨vs,a,ha,e⟩ := mem_touching.mp hv
    rw [← (w a ha).1]
    exact mem_sdiff.mpr ⟨mem_range.mpr (col.bound _ vs),fun k =>
      (mem_sdiff.mp k).2 (mem_image_of_mem c (mem_anchors.mpr ⟨vs,e.symm⟩))⟩
  have le := many.trans (card_le_card sub)
  rw [card_sdiff_of_subset ws,size,card_range] at le
  omega

theorem extend_mixed (low : D ⊆ lowPart G 4 S) (col : FourOn G (S \ D) c)
    (serve : ∀ C, Component G D C →
      (∃ u ∈ C, ¬ Set.InjOn c ↑(anchors G (S \ D) u)) ∨
      ((∀ v ∈ C, degIn G C v = 2) ∧ 3 ≤ ((touching G (S \ D) C).image c).card)) :
    ColOn G S 4 := by
  have finish : ListCol G D (residual G S D c) := by
    apply list_components
    intro C p
    rcases serve C p with ⟨u,hu,bad⟩ | ⟨two,many⟩
    · refine listCol_of_surplus p.conn ?_ hu ?_
      · intro v hv
        rw [p.degree hv]
        exact residual_degree low c v (p.sub hv)
      rw [p.degree hu]
      exact residual_surplus low (p.sub hu) bad
    exact p.triple low two col many
  obtain ⟨d,bc,ok⟩ := glue (fun v hv => mem_range.mpr (col.bound v hv)) col.valid finish
  exact ⟨d,fun v hv => mem_range.mp (bc v hv),ok⟩

theorem Component.supply (p : Component G D C) (low : D ⊆ lowPart G 4 S)
    (two : ∀ v ∈ C, degIn G C v = 2) : 6 ≤ crossing G (S \ D) C := by
  have row (v) (hv : v ∈ C) : degIn G (S \ D) v = 2 := by
    have h := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) v
    rw [union_sdiff_of_subset (low.trans (filter_subset ..)),
      (mem_filter.mp (low (p.sub hv))).2,← p.degree hv,two v hv] at h
    omega
  rw [crossing,sum_const_nat row]
  obtain ⟨a,ha⟩ := p.nonempty
  have k := degIn_card (G := G) ha
  rw [two _ ha] at k
  omega

end Static
end BK9.V3
