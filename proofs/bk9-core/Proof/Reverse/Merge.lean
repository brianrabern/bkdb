import Reverse.Trace

/-! Adapted from BK9.MuleLemmas.merge in evidence/lean/BK9/MuleLemmas.lean.
For a pair of independent sets, count only one neighbour for the opposite
merged set, using the image condition in the degree check. -/
open Finset
namespace BK9.Reverse
open MuleLists MuleLemmas
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem merge_sharp (hG : ChildMinimal G) (G₁ : SimpleGraph V) [DecidableRel G₁.Adj]
    (hle : ∀ u v, G.Adj u v → G₁.Adj u v) {R S T : Finset V}
    (hS : S ⊆ R) (hT : T ⊆ R) (hST : Disjoint S T) (iS : Indep G₁ S) (iT : Indep G₁ T)
    (hsmall : R ≠ univ ∨ 2 ≤ S.card)
    (hdeg : ∀ v ∈ R, v ∉ S → v ∉ T → degIn G₁ R v ≤ 9)
    (nS : (nb G₁ (R \ (S ∪ T)) S).card + 1 ≤ 9)
    (nT : (nb G₁ (R \ (S ∪ T)) T).card + 1 ≤ 9)
    (k0 : ∀ K ⊆ R \ (S ∪ T), K.card = 9 → CliqueOn G₁ K → False)
    (kS : ∀ K ⊆ nb G₁ (R \ (S ∪ T)) S, K.card = 8 → CliqueOn G₁ K → False)
    (kT : ∀ K ⊆ nb G₁ (R \ (S ∪ T)) T, K.card = 8 → CliqueOn G₁ K → False)
    (kST : ∀ K, K ⊆ nb G₁ (R \ (S ∪ T)) S → K ⊆ nb G₁ (R \ (S ∪ T)) T → K.card = 7 →
      CliqueOn G₁ K → False) :
    ∃ c, Good G₁ c R ∧ (∀ u ∈ S, ∀ v ∈ S, c u = c v) ∧ ∀ u ∈ T, ∀ v ∈ T, c u = c v := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | ⟨r₀, -⟩
  · refine ⟨fun _ => 0, ⟨fun v hv => absurd hv (notMem_empty v), fun v hv =>
      absurd hv (notMem_empty v)⟩, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, S.Nonempty → s ∈ S := by
    by_cases h : S.Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨r₀, fun h' => absurd h' h⟩
  obtain ⟨t, ht⟩ : ∃ t, T.Nonempty → t ∈ T := by
    by_cases h : T.Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨r₀, fun h' => absurd h' h⟩
  have dST : ∀ v, v ∈ S → v ∈ T → False := fun v h h' => Finset.disjoint_left.mp hST h h'
  obtain ⟨f, fS, fT, f0⟩ : ∃ f : V → V, (∀ v ∈ S, f v = s) ∧ (∀ v ∈ T, f v = t) ∧
      ∀ v, v ∉ S → v ∉ T → f v = v := by
    refine ⟨fun v => if v ∈ S then s else if v ∈ T then t else v, ?_, ?_, ?_⟩
    · intro v hv; simp [hv]
    · intro v hv
      have h : v ∉ S := fun h => dST v h hv
      simp [hv, h]
    · intro v h1 h2; simp [h1, h2]
  -- membership of `f v` tells where `v` lies
  have gS : ∀ v, f v ∈ S → v ∈ S := by
    intro v hv
    by_contra h
    by_cases h' : v ∈ T
    · rw [fT v h'] at hv; exact dST t hv (ht ⟨v, h'⟩)
    · rw [f0 v h h'] at hv; exact h hv
  have gT : ∀ v, f v ∈ T → v ∈ T := by
    intro v hv
    by_contra h
    by_cases h' : v ∈ S
    · rw [fS v h'] at hv; exact dST s (hs ⟨v, h'⟩) hv
    · rw [f0 v h' h] at hv; exact h hv
  have mS : ∀ v ∈ S, f v ∈ S := fun v hv => by rw [fS v hv]; exact hs ⟨v, hv⟩
  have mT : ∀ v ∈ T, f v ∈ T := fun v hv => by rw [fT v hv]; exact ht ⟨v, hv⟩
  have g0 : ∀ v, f v ∉ S → f v ∉ T → f v = v :=
    fun v h1 h2 => f0 v (fun h => h1 (mS v h)) (fun h => h2 (mT v h))
  have fR : ∀ v ∈ R, f v ∈ R := by
    intro v hv
    by_cases h1 : v ∈ S
    · exact hS (mS v h1)
    · by_cases h2 : v ∈ T
      · exact hT (mT v h2)
      · rw [f0 v h1 h2]; exact hv
  let G' : SimpleGraph V :=
    { Adj := fun a b => a ≠ b ∧ ∃ u ∈ R, ∃ v ∈ R, f u = a ∧ f v = b ∧ G₁.Adj u v
      symm := ⟨by
        rintro a b ⟨hab, u, hu, v, hv, h1, h2, h3⟩
        exact ⟨hab.symm, v, hv, u, hu, h2, h1, h3.symm⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hA : R.image f ≠ univ := by
    intro h
    rcases hsmall with h1 | h1
    · refine h1 (univ_subset_iff.mp ?_)
      rw [← h]
      exact image_subset_iff.mpr fR
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
      have key : ∀ a ∈ S, a = s := by
        intro a ha
        obtain ⟨v, -, hv⟩ := mem_image.mp (by rw [h]; exact mem_univ a : a ∈ R.image f)
        rw [← hv]
        exact fS v (gS v (by rw [hv]; exact ha))
      exact hab ((key a ha).trans (key b hb).symm)
  have X0 : ∀ v ∈ R, v ∉ S → v ∉ T → v ∈ R \ (S ∪ T) := by
    intro v h1 h2 h3
    exact mem_sdiff.mpr ⟨h1, fun h => (mem_union.mp h).elim h2 h3⟩
  -- neighbours of the merged vertices
  have nbS : ∀ a b, a ∈ S → G'.Adj a b → b ∈ nb G₁ (R \ (S ∪ T)) S ∨ b ∈ T := by
    rintro a b ha ⟨-, u, hu, v, hv, h1, h2, h3⟩
    have huS : u ∈ S := gS u (by rw [h1]; exact ha)
    by_cases hvT : v ∈ T
    · right; rw [← h2]; exact mT v hvT
    · have hvS : v ∉ S := fun h => iS u huS v h h3
      left
      rw [← h2, f0 v hvS hvT]
      exact mem_nb.mpr ⟨X0 v hv hvS hvT, u, huS, h3⟩
  have nbT : ∀ a b, a ∈ T → G'.Adj a b → b ∈ nb G₁ (R \ (S ∪ T)) T ∨ b ∈ S := by
    rintro a b ha ⟨-, u, hu, v, hv, h1, h2, h3⟩
    have huT : u ∈ T := gT u (by rw [h1]; exact ha)
    by_cases hvS : v ∈ S
    · right; rw [← h2]; exact mS v hvS
    · have hvT : v ∉ T := fun h => iT u huT v h h3
      left
      rw [← h2, f0 v hvS hvT]
      exact mem_nb.mpr ⟨X0 v hv hvS hvT, u, huT, h3⟩
  have edge : ∀ u ∈ R, ∀ v ∈ R, G₁.Adj u v → G'.Adj (f u) (f v) := by
    intro u hu v hv huv
    refine ⟨?_, u, hu, v, hv, rfl, rfl, huv⟩
    intro he
    by_cases h1 : u ∈ S
    · exact iS u h1 v (gS v (he ▸ mS u h1)) huv
    · by_cases h2 : u ∈ T
      · exact iT u h2 v (gT v (he ▸ mT u h2)) huv
      · have h3 : v ∉ S := fun h => h1 (gS u (he ▸ mS v h))
        have h4 : v ∉ T := fun h => h2 (gT u (he ▸ mT v h))
        rw [f0 u h1 h2, f0 v h3 h4] at he
        exact huv.ne he
  have hcol : ColOn G' (R.image f) 8 := by
    refine hG.child G' f R hA ?_ ?_ ?_
    · intro u hu v hv huv
      exact edge u hu v hv (hle u v huv)
    · intro a ha
      by_cases h1 : a ∈ S
      · refine (card_le_card (t := nb G₁ (R \ (S ∪ T)) S ∪ {t}) ?_).trans
          ((card_union_le _ _).trans (by simpa only [card_singleton] using nS))
        intro b hb
        apply mem_union.mpr
        refine (nbS a b h1 (mem_anchors.mp hb).2).imp_right fun bh => ?_
        obtain ⟨v, -, rfl⟩ := mem_image.mp (mem_anchors.mp hb).1
        exact mem_singleton.mpr (fT v (gT v bh))
      · by_cases h2 : a ∈ T
        · refine (card_le_card (t := nb G₁ (R \ (S ∪ T)) T ∪ {s}) ?_).trans
            ((card_union_le _ _).trans (by simpa only [card_singleton] using nT))
          intro b hb
          apply mem_union.mpr
          refine (nbT a b h2 (mem_anchors.mp hb).2).imp_right fun bh => ?_
          obtain ⟨v, -, rfl⟩ := mem_image.mp (mem_anchors.mp hb).1
          exact mem_singleton.mpr (fS v (gS v bh))
        · obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
          have h3 := g0 v h1 h2
          rw [h3] at h1 h2 ⊢
          refine (card_le_card (t := (anchors G₁ R v).image f) ?_).trans
            (card_image_le.trans (hdeg v hv h1 h2))
          intro b hb
          obtain ⟨-, u, hu, w, hw, e1, e2, e3⟩ := (mem_anchors.mp hb).2
          have : u = v := by
            rw [← g0 u (by rw [e1]; exact h1) (by rw [e1]; exact h2), e1]
          subst this
          exact mem_image.mpr ⟨w, mem_anchors.mpr ⟨hw, e3⟩, e2⟩
    · intro K hK hcl
      have hKadj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G'.Adj a b := fun a ha b hb hab =>
        hcl.isClique ha hb hab
      have hKc := hcl.card_eq
      have hKS : (K ∩ S).card ≤ 1 := by
        refine card_le_one.mpr ?_
        have : ∀ a ∈ K ∩ S, a = s := by
          intro a ha
          obtain ⟨v, -, rfl⟩ := mem_image.mp (hK (mem_inter.mp ha).1)
          exact fS v (gS v (mem_inter.mp ha).2)
        intro a ha b hb
        rw [this a ha, this b hb]
      have hKT : (K ∩ T).card ≤ 1 := by
        refine card_le_one.mpr ?_
        have : ∀ a ∈ K ∩ T, a = t := by
          intro a ha
          obtain ⟨v, -, rfl⟩ := mem_image.mp (hK (mem_inter.mp ha).1)
          exact fT v (gT v (mem_inter.mp ha).2)
        intro a ha b hb
        rw [this a ha, this b hb]
      let K0 := K \ (S ∪ T)
      have hK0 : K0 ⊆ R \ (S ∪ T) := by
        intro a ha
        obtain ⟨haK, haST⟩ := mem_sdiff.mp ha
        obtain ⟨v, hv, rfl⟩ := mem_image.mp (hK haK)
        exact mem_sdiff.mpr ⟨fR v hv, haST⟩
      have hcard : K0.card + (K ∩ S).card + (K ∩ T).card = 9 := by
        have h1 := card_sdiff_add_card_inter K (S ∪ T)
        rw [inter_union_distrib_left, card_union_of_disjoint
          (hST.mono inter_subset_right inter_subset_right)] at h1
        have : K0.card = (K \ (S ∪ T)).card := rfl
        omega
      have h0 : ∀ u, f u ∈ K0 → f u = u := fun u hu => by
        have := (mem_sdiff.mp hu).2
        exact g0 u (fun h => this (mem_union_left _ h)) (fun h => this (mem_union_right _ h))
      have hKcl : CliqueOn G₁ K0 := by
        intro a ha b hb hab
        obtain ⟨-, u, hu, v, hv, e1, e2, e3⟩ :=
          hKadj a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hab
        rw [← e1] at ha
        rw [← e2] at hb
        rw [← e1, ← e2, h0 u ha, h0 v hb]
        exact e3
      have inS : (K ∩ S).Nonempty → K0 ⊆ nb G₁ (R \ (S ∪ T)) S := by
        rintro ⟨a, ha⟩ b hb
        obtain ⟨haK, haS⟩ := mem_inter.mp ha
        obtain ⟨hbK, hbS⟩ := mem_sdiff.mp hb
        have hab : a ≠ b := fun h => hbS (mem_union_left _ (h ▸ haS))
        exact (nbS a b haS (hKadj a haK b hbK hab)).resolve_right
          fun h => hbS (mem_union_right _ h)
      have inT : (K ∩ T).Nonempty → K0 ⊆ nb G₁ (R \ (S ∪ T)) T := by
        rintro ⟨a, ha⟩ b hb
        obtain ⟨haK, haS⟩ := mem_inter.mp ha
        obtain ⟨hbK, hbS⟩ := mem_sdiff.mp hb
        have hab : a ≠ b := fun h => hbS (mem_union_right _ (h ▸ haS))
        exact (nbT a b haS (hKadj a haK b hbK hab)).resolve_right
          fun h => hbS (mem_union_left _ h)
      rcases (K ∩ S).eq_empty_or_nonempty with e1 | e1 <;>
        rcases (K ∩ T).eq_empty_or_nonempty with e2 | e2
      · rw [e1, e2, card_empty] at hcard
        exact k0 K0 hK0 (by omega) hKcl
      · have := card_pos.mpr e2
        rw [e1, card_empty] at hcard
        exact kT K0 (inT e2) (by omega) hKcl
      · have := card_pos.mpr e1
        rw [e2, card_empty] at hcard
        exact kS K0 (inS e1) (by omega) hKcl
      · have := card_pos.mpr e1
        have := card_pos.mpr e2
        exact kST K0 (inS e1) (inT e2) (by omega) hKcl
  obtain ⟨d, hd1, hd2⟩ := hcol
  refine ⟨fun v => d (f v), ⟨fun v hv => hd1 _ (mem_image_of_mem f hv), ?_⟩, ?_, ?_⟩
  · intro u hu v hv huv
    exact hd2 _ (mem_image_of_mem f hu) _ (mem_image_of_mem f hv) (edge u hu v hv huv)
  · intro u hu v hv; simp only [fS u hu, fS v hv]
  · intro u hu v hv; simp only [fT u hu, fT v hv]

end BK9.Reverse
