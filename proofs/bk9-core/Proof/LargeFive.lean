import DoubleRepeat

/-! # A353 v2 III §2, every five meeting a seven lies in a seven -/

open Finset
namespace BK9.V3.Tips
open Reverse MuleLists MuleLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B : Finset V} {a b : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem inter_full (h : G.IsNClique a A) (k : G.IsNClique b B)
    {v u : V} (hv : v ∈ A ∩ B) (hu : u ∈ A ∪ B) (ne : u ≠ v) : G.Adj v u := by
  obtain ⟨i, j⟩ := mem_inter.mp hv
  exact (mem_union.mp hu).elim (fun p => h.isClique i p ne.symm)
    (fun p => k.isClique j p ne.symm)

/-- A common vertex leaves room for at most ten vertices in the union. -/
theorem union_ten (m : Minimum G) (h : G.IsNClique a A) (k : G.IsNClique b B)
    (hit : ¬ Disjoint A B) : (A ∪ B).card ≤ 10 := by
  obtain ⟨v, i, j⟩ := not_disjoint_iff.mp hit
  have e := (le_degIn_of_subset (G := G) (v := v) (erase_subset v (A ∪ B))
    (fun _ q => inter_full h k (mem_inter.mpr ⟨i,j⟩) (mem_erase.mp q).2 (mem_erase.mp q).1)).trans
      ((degIn_le_degree _ _).trans (m.degree_le v))
  rw [card_erase_of_mem (mem_union_left _ i)] at e
  omega

theorem union_eight (m : Minimum G) (h : G.IsNClique a A) (k : G.IsNClique b B)
    (three : 3 ≤ (A ∩ B).card) : (A ∪ B).card ≤ 8 :=
  BK9.F.Parts.small m (inter_subset_left.trans subset_union_left) three
    (fun _ i _ j => inter_full h k i j)

/-- No wing row can be universal when the intersection already has two
vertices and the union has order greater than eight. -/
theorem miss_cross (m : Minimum G) (h : G.IsNClique a A) (k : G.IsNClique b B)
    (two : 2 ≤ (A ∩ B).card) (big : 8 < (A ∪ B).card) :
    ∀ p ∈ A \ B, ∃ q ∈ B \ A, ¬ G.Adj p q := by
  intro p hp
  by_contra! all
  obtain ⟨pa, pb⟩ := mem_sdiff.mp hp
  have sub : insert p (A ∩ B) ⊆ A ∪ B := insert_subset (mem_union_left _ pa)
    (inter_subset_left.trans subset_union_left)
  exact (not_le_of_gt big) (BK9.F.Parts.small m sub (by
    rw [card_insert_of_notMem (by simp [pb])]; omega) (by
      intro v hv u hu ne
      rcases mem_insert.mp hv with rfl | i
      · by_cases ua : u ∈ A
        · exact h.isClique pa ua ne.symm
        exact all u (mem_sdiff.mpr ⟨(mem_union.mp hu).resolve_left ua, ua⟩)
      exact inter_full h k i hu ne))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem two_cross_pairs (na : 2 ≤ A.card) (nb : 2 ≤ B.card)
    (i : ∀ p ∈ A, ∃ q ∈ B, ¬ G.Adj p q) (j : ∀ q ∈ B, ∃ p ∈ A, ¬ G.Adj q p) :
    ∃ p ∈ A, ∃ r ∈ A, ∃ q ∈ B, ∃ s ∈ B,
      p ≠ r ∧ q ≠ s ∧ ¬ G.Adj p q ∧ ¬ G.Adj r s := by
  obtain ⟨p, hp, r, hr, pr⟩ := one_lt_card.mp na
  obtain ⟨q, hq, pq⟩ := i p hp
  obtain ⟨s, hs, rs⟩ := i r hr
  by_cases qs : q = s
  · subst s
    obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.mp nb
    obtain ⟨w, hw, wq⟩ : ∃ w ∈ B, w ≠ q := by
      by_cases e : u = q
      · exact ⟨v, hv, e ▸ uv.symm⟩
      · exact ⟨u, hu, e⟩
    obtain ⟨t, ht, wt⟩ := j w hw
    by_cases e : t = p
    · subst t
      exact ⟨p, hp, r, hr, w, hw, q, hq, pr, wq, fun e => wt e.symm, rs⟩
    exact ⟨p, hp, t, ht, q, hq, w, hw, Ne.symm e, wq.symm, pq, fun e => wt e.symm⟩
  exact ⟨p, hp, r, hr, q, hq, s, hs, pr, qs, pq, rs⟩

/-- B800. A seven and a five cannot have precisely two common vertices. -/
theorem not_two_seven_five (m : Minimum G) (h : G.IsNClique 7 A) (k : G.IsNClique 5 B) :
    (A ∩ B).card ≠ 2 := by
  intro two
  have size := card_union_add_card_inter A B
  rw [h.card_eq, k.card_eq, two] at size
  have na := card_sdiff_add_card_inter A B
  have nb := card_sdiff_add_card_inter B A
  rw [inter_comm] at nb
  rw [h.card_eq, two] at na
  rw [k.card_eq, two] at nb
  obtain ⟨p, hp, r, hr, q, hq, s, hs, pr, qs, pq, rs⟩ := two_cross_pairs
    (A := A \ B) (B := B \ A) (by omega) (by omega)
    (miss_cross m h k two.ge (by omega))
    (miss_cross m k h (by rw [inter_comm]; omega) (by rw [union_comm]; omega))
  have ne (u) (i : u ∈ A \ B) (v) (j : v ∈ B \ A) : u ≠ v :=
    fun e => (mem_sdiff.mp i).2 (e.symm ▸ (mem_sdiff.mp j).1)
  have cost (u) (i : u ∈ A \ B) (v) (j : v ∈ B \ A) : Fits G (A ∪ B) u v := by
    have x := BK9.F.outer h (mem_sdiff.mp i).1
    have y := BK9.F.outer k (mem_sdiff.mp j).1
    have eu := degIn_mono (G := G) (show univ \ (A ∪ B) ⊆ univ \ A from
      sdiff_subset_sdiff (Subset.refl _) subset_union_left) u
    have ev := degIn_mono (G := G) (show univ \ (A ∪ B) ⊆ univ \ B from
      sdiff_subset_sdiff (Subset.refl _) subset_union_right) v
    have := m.degree_le u
    have := m.degree_le v
    unfold Fits
    omega
  have a : A \ B ⊆ (A ∪ B) \ (A ∩ B) := by intro v; simp; tauto
  have b : B \ A ⊆ (A ∪ B) \ (A ∩ B) := by intro v; simp; tauto
  refine double_repeat m (inter_subset_left.trans subset_union_left) two.ge ?_
    (a hp) (b hq) (a hr) (b hs) pq rs (ne _ hp _ hq) pr (ne _ hp _ hs)
    (ne _ hr _ hq) qs (ne _ hr _ hs) (cost _ hp _ hq) (cost _ hr _ hs)
  intro v hv u hu
  exact inter_full h k hv (mem_sdiff.mp hu).1 (fun e => (mem_sdiff.mp hu).2 (e.symm ▸ hv))

theorem seven_five_inter (m : Minimum G) (h : G.IsNClique 7 A) (k : G.IsNClique 5 B)
    (hit : ¬ Disjoint A B) : 4 ≤ (A ∩ B).card := by
  have size := card_union_add_card_inter A B
  rw [h.card_eq, k.card_eq] at size
  have ub := union_ten m h k hit
  have n := not_two_seven_five m h k
  have := union_eight m h k (by omega)
  omega

/-- Every five through a vertex of a seven lies in a seven, with the
larger clique contained in the union of the original two. -/
theorem five_in_seven_local (m : Minimum G) (h : G.IsNClique 7 A) (k : G.IsNClique 5 B)
    (hit : ¬ Disjoint A B) : ∃ Q, G.IsNClique 7 Q ∧ B ⊆ Q ∧ Q ⊆ A ∪ B := by
  by_cases sub : B ⊆ A
  · exact ⟨A, h, sub, subset_union_left⟩
  obtain ⟨p, hp, pa⟩ := not_subset.mp sub
  have size := card_union_add_card_inter A B
  rw [h.card_eq, k.card_eq] at size
  have lo := seven_five_inter m h k hit
  have high := lo.trans (le_degIn_of_subset (G := G) (v := p) inter_subset_left
    (fun v hv => k.isClique hp (mem_inter.mp hv).2 (fun e => pa (e.symm ▸ (mem_inter.mp hv).1))))
  have raw : 6 ≤ (anchors G A p).card := by
    change 6 ≤ degIn G A p
    by_contra! few
    have n : 7 ≤ A.card := h.card_eq.ge
    have cap := at_most_three m (by omega : degIn G A p ≤ 5) n (fun _ i _ j => h.isClique i j)
    omega
  have bsub : B.erase p ⊆ anchors G A p := by
    have eq : A ∪ B = insert p A := by
      symm
      refine eq_of_subset_of_card_le (insert_subset (mem_union_right _ hp) subset_union_left) ?_
      rw [card_insert_of_notMem pa, h.card_eq]
      omega
    intro v hv
    obtain ⟨vp, vb⟩ := mem_erase.mp hv
    have i : v ∈ A ∪ B := mem_union_right _ vb
    rw [eq] at i
    exact mem_anchors.mpr ⟨(mem_insert.mp i).resolve_left vp, k.isClique hp vb vp.symm⟩
  obtain ⟨T, t, n⟩ := exists_subset_card_eq
    (show 2 ≤ (anchors G A p \ B.erase p).card by
      have := card_sdiff_add_card_eq_card bsub
      rw [card_erase_of_mem hp, k.card_eq] at this
      omega)
  have incl := union_subset bsub (t.trans (sdiff_subset (s := anchors G A p) (t := B.erase p)))
  have six : G.IsNClique 6 (B.erase p ∪ T) := by
    refine ⟨fun _ i _ j => h.isClique (mem_anchors.mp (incl i)).1 (mem_anchors.mp (incl j)).1, ?_⟩
    rw [card_union_of_disjoint (disjoint_sdiff.mono_right t), card_erase_of_mem hp, k.card_eq, n]
  refine ⟨_, six.insert (fun _ i => (mem_anchors.mp (incl i)).2), ?_, ?_⟩
  · conv_lhs => rw [← insert_erase hp]
    exact insert_subset_insert _ subset_union_left
  · exact insert_subset (mem_union_right _ hp) ((incl.trans (filter_subset ..)).trans subset_union_left)

theorem five_in_seven (m : Minimum G) (h : G.IsNClique 7 A) (k : G.IsNClique 5 B)
    (hit : ¬ Disjoint A B) : ∃ Q, G.IsNClique 7 Q ∧ B ⊆ Q := by
  obtain ⟨Q, q, sub, _⟩ := five_in_seven_local m h k hit
  exact ⟨Q, q, sub⟩

end BK9.V3.Tips
