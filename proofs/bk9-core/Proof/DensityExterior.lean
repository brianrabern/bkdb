import DensityTriangle

/-! # The two consequences of the proper-set bound used at k = 5 -/

namespace BK9.V3.DensityMinimum
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S R Q : Finset V}

/-- A large proper set of potential at most twelve contains every high vertex. -/
theorem all_highs (m : DensityMinimum G S) (sub : R ⊂ S) (large : 5 ≤ R.card)
    (small : potential G R ≤ 12) {v : V} (hv : v ∈ S) (high : 5 ≤ degIn G S v) :
    v ∈ R := by
  by_contra no
  have out := mem_sdiff.mpr ⟨hv,no⟩
  by_cases n : 2 ≤ (S \ R).card
  · have := (mem_filter.mp ((m.triangle sub large n small).2.2.2.2 out)).2
    omega
  · have eq : S \ R = {v} := eq_of_subset_of_card_le (singleton_subset_iff.mpr out)
      (by simp; omega) |>.symm
    have erase : S.erase v = R := by
      rw [← sdiff_singleton_eq_erase, ← eq, Finset.sdiff_sdiff_eq_self sub.1]
    have := m.large
    rw [← erase,potential_erase G hv] at small
    omega

/-- In a four-clique inside a low-potential proper set, at most two vertices
have neighbours outside the set. The singleton exterior is treated separately. -/
theorem border_four (m : DensityMinimum G S) (sub : R ⊂ S) (large : 5 ≤ R.card)
    (small : potential G R ≤ 12) (qr : Q ⊆ R) (cl : CliqueOn G Q) (four : Q.card = 4) :
    (Q ∩ border G S R).card ≤ 2 := by
  by_cases n : 2 ≤ (S \ R).card
  · obtain ⟨_,_,size,tri,low⟩ := m.triangle sub large n small
    obtain ⟨c,bc,oc⟩ := m.critical.colour_proper sub
    have hc : FourOn G (S \ (S \ R)) c := by
      rw [Finset.sdiff_sdiff_eq_self sub.1]
      exact ⟨bc,oc⟩
    obtain ⟨C,two,contacts⟩ := m.critical.cycle_contacts low (clique_two_conn tri)
      (card_pos.mp (by omega)) (fun v hv => by have := tri.degIn_add_one hv; omega) hc
    have inj : Set.InjOn c ↑(Q ∩ border G S R) := by
      intro a ha b hb eq
      have aq := (mem_inter.mp ha).1
      have bq := (mem_inter.mp hb).1
      by_contra ne
      exact oc a (qr aq) b (qr bq) (cl a aq b bq ne) eq
    have all : (Q ∩ border G S R).image c ⊆ C := by
      apply image_subset_iff.mpr
      intro w hw
      obtain ⟨hr,v,hv,e⟩ := mem_border.mp (mem_inter.mp hw).2
      rw [← contacts v hv,Finset.sdiff_sdiff_eq_self sub.1]
      exact mem_image_of_mem _ (mem_anchors.mpr ⟨hr,e.symm⟩)
    rw [← card_image_of_injOn inj]
    exact (card_le_card all).trans two.le
  · obtain ⟨v,hv⟩ := sdiff_nonempty.mpr sub.2
    have out : v ∈ S \ Q := mem_sdiff.mpr
      ⟨(mem_sdiff.mp hv).1,fun h => (mem_sdiff.mp hv).2 (qr h)⟩
    refine le_trans (card_le_card ?_) (m.two_contacts (qr.trans sub.1) cl four out)
    intro w hw
    obtain ⟨wq,hb⟩ := mem_inter.mp hw
    obtain ⟨_,u,hu,e⟩ := mem_border.mp hb
    have uv := card_le_one.mp (show (S \ R).card ≤ 1 by omega) u hu v hv
    exact mem_anchors.mpr ⟨wq,uv ▸ e.symm⟩

end BK9.V3.DensityMinimum
