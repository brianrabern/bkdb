import DensityBoundary

/-! # Four-cliques in a minimum density counterexample -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q D : Finset V} {u v : V}

omit [DecidableRel G.Adj] in
theorem clique_two_conn (cl : CliqueOn G D) : TwoConnOn G D := by
  have conn {A : Finset V} (sub : A ⊆ D) : ConnOn G A := by
    intro a ha b hb
    by_cases eq : a = b
    · subst b; exact .refl
    · exact .single ⟨cl a (sub ha) b (sub hb) eq,hb⟩
  exact ⟨conn Subset.rfl, fun _ _ => conn (erase_subset ..)⟩

theorem low_four_contact (qs : Q ⊆ S) (cl : CliqueOn G Q) (four : Q.card = 4)
    (hu : u ∈ Q) (lo : degIn G S u = 4) :
    ∃ a, anchors G (S \ Q) u = {a} := by
  have d := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := S)) u
  rw [union_sdiff_of_subset qs, lo] at d
  have := cl.degIn_add_one hu
  exact card_eq_one.mp (show degIn G (S \ Q) u = 1 by omega)

theorem CriticalOn.contact_colour {c : V → ℕ} (h : CriticalOn G S)
    (low : D ⊆ lowPart G 4 S) (cl : CliqueOn G D) (hc : FourOn G (S \ D) c)
    (hu : u ∈ D) (hv : v ∈ D) {a : V} (ha : a ∈ anchors G (S \ D) u) :
    ∃ b ∈ anchors G (S \ D) v, c b = c a := by
  obtain ⟨W,common⟩ := h.common_list low (clique_two_conn cl) ⟨u,hu⟩ hc
  have eq (w) (hw : w ∈ D) : (anchors G (S \ D) w).image c = range 4 \ W := by
    rw [← (common w hw).1]
    exact (Finset.sdiff_sdiff_eq_self (image_subset_iff.mpr
      (fun t ht => mem_range.mpr (hc.bound _ (mem_anchors.mp ht).1)))).symm
  apply mem_image.mp
  rw [eq v hv, ← eq u hu]
  exact mem_image_of_mem _ ha

namespace DensityMinimum

theorem six (m : DensityMinimum G S) : 6 ≤ S.card := by
  by_contra! lt
  have n := m.critical.order_ge
  have hg := m.critical.crit.clique_of_degIn_le (by decide)
    (fun _ h => by have := degIn_card (G := G) h; omega)
  exact m.nonOre (.five (by omega) (fun _ h _ k ne => hg.1 h k ne))

variable [Finite V]

/-- A vertex outside a four-clique misses at least two vertices of it. -/
theorem two_contacts (m : DensityMinimum G S) (qs : Q ⊆ S) (cl : CliqueOn G Q)
    (four : Q.card = 4) (hv : v ∈ S \ Q) : degIn G Q v ≤ 2 := by
  obtain ⟨vs,vq⟩ := mem_sdiff.mp hv
  have size : (insert v Q).card = 5 := by rw [card_insert_of_notMem vq, four]
  have sub : insert v Q ⊂ S := ssubset_of_subset_of_ne (insert_subset vs qs) (by
    intro eq; rw [eq] at size; have := m.six; omega)
  have step := potential_erase G (mem_insert_self v Q)
  have deg : degIn G (insert v Q) v = degIn G Q v := by
    simp [degIn, anchors, filter_insert]
  rw [erase_insert vq, deg] at step
  have val : potential G Q = 12 := by
    have d (w) (hw : w ∈ Q) : (9 - 2 * (degIn G Q w : ℤ)) = 3 := by
      have := cl.degIn_add_one hw
      omega
    rw [potential, sum_congr rfl d, sum_const, four]
    norm_num
  have := m.ten sub size.ge
  omega

theorem same_contact (m : DensityMinimum G S) (qs : Q ⊆ S) (cl : CliqueOn G Q)
    (four : Q.card = 4) (hu : u ∈ Q) (hv : v ∈ Q)
    (lu : degIn G S u = 4) (lv : degIn G S v = 4) :
    anchors G (S \ Q) u = anchors G (S \ Q) v := by
  obtain ⟨a, eq⟩ := low_four_contact qs cl four hu lu
  obtain ⟨b, eq'⟩ := low_four_contact qs cl four hv lv
  obtain ⟨sa,ua⟩ := mem_anchors.mp (show a ∈ anchors G (S \ Q) u by simp [eq])
  obtain ⟨sb,_⟩ := mem_anchors.mp (show b ∈ anchors G (S \ Q) v by simp [eq'])
  by_cases ab : a = b
  · rw [eq,eq',ab]
  let D : Finset V := {u,v}
  have dq : D ⊆ Q := insert_subset hu (singleton_subset_iff.mpr hv)
  have ud : u ∈ D := by simp [D]
  have vd : v ∈ D := by simp [D]
  have low : D ⊆ lowPart G 4 S := by
    intro w hw
    refine mem_filter.mpr ⟨qs (dq hw),?_⟩
    rcases mem_insert.mp hw with h | h
    · exact h.symm ▸ lu
    · exact (mem_singleton.mp h).symm ▸ lv
  have small : S \ D ⊂ S := sdiff_ssubset (dq.trans qs) ⟨u,ud⟩
  have sub : S \ Q ⊆ S \ D := sdiff_subset_sdiff Subset.rfl dq
  obtain ⟨c,hc,diff⟩ := m.separate_all _ small a (sub sa) b (sub sb) ab
  have cd : CliqueOn G D := fun p hp q hq => cl p (dq hp) q (dq hq)
  obtain ⟨w,hw,same⟩ := m.critical.contact_colour low cd hc ud vd
    (mem_anchors.mpr ⟨sub sa,ua⟩)
  by_cases wq : w ∈ Q
  · have nw := (mem_sdiff.mp (mem_anchors.mp hw).1).2
    have uw : G.Adj u w := cl u hu w wq (by rintro rfl; exact nw ud)
    have inj := m.critical.no_repetition low (clique_two_conn cd).1 hc ud
    have wa := inj (show w ∈ anchors G (S \ D) u from
      mem_anchors.mpr ⟨(mem_anchors.mp hw).1,uw⟩)
      (show a ∈ anchors G (S \ D) u from mem_anchors.mpr ⟨sub sa,ua⟩) same
    exact ((mem_sdiff.mp sa).2 (wa ▸ wq)).elim
  · have wb : w ∈ anchors G (S \ Q) v := mem_anchors.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_anchors.mp hw).1).1, wq⟩,(mem_anchors.mp hw).2⟩
    rw [eq', mem_singleton] at wb
    exact (diff (same.symm.trans (congrArg c wb))).elim

/-- At most two of the vertices of a four-clique have degree four. -/
theorem two_lows (m : DensityMinimum G S) (qs : Q ⊆ S) (cl : CliqueOn G Q)
    (four : Q.card = 4) : (Q.filter fun w => degIn G S w = 4).card ≤ 2 := by
  by_cases e : (Q.filter fun w => degIn G S w = 4).Nonempty
  · obtain ⟨u,hu⟩ := e
    obtain ⟨uq,lu⟩ := mem_filter.mp hu
    obtain ⟨a,eq⟩ := low_four_contact qs cl four uq lu
    have ha := (mem_anchors.mp (show a ∈ anchors G (S \ Q) u by simp [eq])).1
    refine le_trans (card_le_card ?_) (m.two_contacts qs cl four ha)
    intro v hv
    obtain ⟨vq,lv⟩ := mem_filter.mp hv
    rw [m.same_contact qs cl four uq vq lu lv] at eq
    exact mem_anchors.mpr ⟨vq,(mem_anchors.mp (show a ∈ anchors G (S \ Q) v by simp [eq])).2.symm⟩
  · simp [not_nonempty_iff_eq_empty.mp e]

end DensityMinimum
end BK9.V3
