import Seven.Kernel

/-! Identifying two sets in a smaller graph.
For a pair of independent sets, count only one neighbour for the opposite
merged set, using the image condition in the degree check. -/
open Finset
namespace BK9.Reverse
open Extension MergeFacts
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

/-! Six-clique overlap in the absence of K₇. A single pair-merging
argument covers intersections of sizes two, three and four. -/
open Finset
namespace BK9.Reverse
open Extension MergeFacts
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B R D U F : Finset V} {p q r s : V}

theorem extend_pairs (g : Minimum G) {c : V → ℕ} (hc : Good G c R)
    (hd : Disjoint D R) (hp : p ∈ R) (hr : r ∈ R) (hq : q ∈ R) (hs : s ∈ R)
    (pq : p ≠ q) (ps : p ≠ s) (rq : r ≠ q) (rs : r ≠ s) (qs : q ≠ s)
    (cp : c p = c q) (cr : c r = c s)
    (h : ∀ v ∈ D, G.Adj v q ∧ G.Adj v s ∧ G.Adj v p ∧ G.Adj v r) :
    ∃ f, (∀ v ∈ R, f v = c v) ∧ Good G f (R ∪ D) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨c,fun _ _ => rfl,by simpa using hc⟩
  | insert v D hv ih =>
    obtain ⟨f,e,d⟩ := ih (hd.mono_left (subset_insert ..)) fun x hx => h x (mem_insert_of_mem hx)
    have vr := disjoint_left.mp hd (mem_insert_self v D)
    have v0 : v ∉ R ∪ D := by simp [vr,hv]
    obtain ⟨vq,vs,_,_⟩ := h v (mem_insert_self ..)
    let N := anchors G (R ∪ D) v
    have sub : ({q,s} : Finset V) ⊆ N := insert_subset
      (mem_anchors.mpr ⟨mem_union_left _ hq,vq⟩)
      (singleton_subset_iff.mpr (mem_anchors.mpr ⟨mem_union_left _ hs,vs⟩))
    have small := card_sdiff_add_card_eq_card sub
    rw [card_pair qs] at small
    have deg : N.card ≤ 9 := (degIn_le_degree _ _).trans (g.degree_le v)
    have sz : (seen G f (R ∪ D) v).card ≤ 7 := by
      have t : seen G f (R ∪ D) v ⊆ (N \ {q,s}).image f := by
        intro a ha
        obtain ⟨x,hx,vx,rfl⟩ := mem_seen.mp ha
        by_cases xq : x = q
        · subst x
          exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨mem_anchors.mpr
            ⟨mem_union_left _ hp,(h v (mem_insert_self ..)).2.2.1⟩,by simp [pq,ps]⟩,
            by rw [e _ hp,e _ hq,cp]⟩
        by_cases xs : x = s
        · subst x
          exact mem_image.mpr ⟨r,mem_sdiff.mpr ⟨mem_anchors.mpr
            ⟨mem_union_left _ hr,(h v (mem_insert_self ..)).2.2.2⟩,by simp [rq,rs]⟩,
            by rw [e _ hr,e _ hs,cr]⟩
        exact mem_image_of_mem f (mem_sdiff.mpr ⟨mem_anchors.mpr ⟨hx,vx⟩,by simp [xq,xs]⟩)
      exact (card_le_card t).trans (card_image_le.trans (by omega))
    obtain ⟨a,ha,n⟩ := exists_notMem_of_card (L := range 8) (F := seen G f (R ∪ D) v)
      (by rw [card_range]; omega)
    refine ⟨Function.update f v a,fun u hu => ?_,?_⟩
    · rw [Function.update_of_ne (fun e : u = v => vr (e ▸ hu)),e u hu]
    · rw [union_insert]
      exact extend_one d v0 (mem_range.mp ha) n

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem no_large (f : G.CliqueFree 7) (K : Finset V) (l : 7 ≤ K.card)
    (c : CliqueOn G K) : False := by
  obtain ⟨S,s,h⟩ := exists_subset_card_eq l
  exact f S ⟨fun _ ha _ hb => c _ (s ha) _ (s hb),h⟩

theorem forbid (g : Minimum G) (f : G.CliqueFree 7) (fs : F ⊆ U) (fl : 2 ≤ F.card)
    (many : ∀ v ∈ U, 5 ≤ degIn G U v)
    (full : ∀ v ∈ F, ∀ u ∈ U \ F, G.Adj v u)
    (hp : p ∈ U \ F) (hq : q ∈ U \ F) (hr : r ∈ U \ F) (hs : s ∈ U \ F)
    (npq : ¬ G.Adj p q) (nrs : ¬ G.Adj r s) (pq : p ≠ q) (pr : p ≠ r)
    (ps : p ≠ s) (rq : r ≠ q) (qs : q ≠ s) (rs : r ≠ s) : False := by
  let P : Finset V := {p,q} ∪ ({r,s} : Finset V)
  let R := (univ \ U) ∪ P
  let D := (U \ F) \ P
  have pu : P ⊆ U \ F := union_subset (insert_subset hp (singleton_subset_iff.mpr hq))
    (insert_subset hr (singleton_subset_iff.mpr hs))
  have a : {p,q} ⊆ R := subset_union_left.trans subset_union_right
  have b : {r,s} ⊆ R := subset_union_right.trans subset_union_right
  have bound : ∀ x ∈ U \ F, degIn G (R \ P) x ≤ 4 := by
    intro x hx
    have hl := many x (mem_sdiff.mp hx).1
    have o := deg_compl g.childMinimal U x
    refine (degIn_mono ?_ x).trans (show degIn G (univ \ U) x ≤ 4 by omega)
    intro u hu
    exact (mem_union.mp (mem_sdiff.mp hu).1).resolve_right (mem_sdiff.mp hu).2
  obtain ⟨c,hc,cp,cr⟩ := merge_sharp g.childMinimal G (fun _ _ e => e)
    a b (by simp [pr.symm,ps.symm,rq,qs.symm]) (indep_pair npq) (indep_pair nrs)
    (Or.inr (by rw [card_pair pq])) (fun v _ _ _ => (degIn_le_degree _ _).trans (g.degree_le v))
    (Nat.add_le_add_right (nb_pair_le.trans (Nat.add_le_add (bound _ hp) (bound _ hq))) 1)
    (Nat.add_le_add_right (nb_pair_le.trans (Nat.add_le_add (bound _ hr) (bound _ hs))) 1)
    (fun K _ h => no_large f K (by omega)) (fun K _ h => no_large f K (by omega))
    (fun K _ h => no_large f K (by omega)) (fun K _ _ h => no_large f K (by omega))
  have eq : R ∪ D = univ \ F := by
    ext v
    simp only [R,D,mem_union,mem_sdiff,mem_univ,true_and]
    have : v ∈ P → v ∈ U ∧ v ∉ F := fun h => mem_sdiff.mp (pu h)
    have : v ∈ F → v ∈ U := fun h => fs h
    tauto
  have dj : Disjoint D R := by
    apply disjoint_left.mpr
    intro v hv h
    obtain ⟨e,m⟩ := mem_sdiff.mp hv
    exact (mem_sdiff.mp ((mem_union.mp h).resolve_right m)).2 (mem_sdiff.mp e).1
  obtain ⟨w,e,hw⟩ := extend_greedy hc dj (by
    intro v hv
    have l := le_degIn_of_subset (G := G) (v := v) (Subset.refl F)
      (fun u hu => (full u hu v (mem_sdiff.mp hv).1).symm)
    have := deg_compl g.childMinimal F v
    rw [eq]
    omega)
  have pp := a (mem_insert_self ..)
  have qq := a (mem_insert_of_mem (mem_singleton_self ..))
  have rr := b (mem_insert_self ..)
  have ss := b (mem_insert_of_mem (mem_singleton_self ..))
  obtain ⟨w',_,hw'⟩ := extend_pairs (D := F) g hw (by rw [eq]; exact disjoint_sdiff)
    (mem_union_left _ pp) (mem_union_left _ rr) (mem_union_left _ qq) (mem_union_left _ ss)
    pq ps rq rs qs (by rw [e _ pp,e _ qq]; exact cp _ (by simp) _ (by simp))
    (by rw [e _ rr,e _ ss]; exact cr _ (by simp) _ (by simp))
    (fun v hv => ⟨full _ hv _ hq,full _ hv _ hs,full _ hv _ hp,full _ hv _ hr⟩)
  rw [eq,sdiff_union_of_subset (subset_univ F)] at hw'
  exact no_good g.childMinimal hw'

omit [Fintype V] [DecidableRel G.Adj] in
theorem miss_cross (f : G.CliqueFree 7) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (x : V) (hx : x ∈ A \ B) : ∃ y ∈ B \ A, ¬ G.Adj x y := by
  by_contra! n
  obtain ⟨xa,xb⟩ := mem_sdiff.mp hx
  refine f (insert x B) (b.insert fun y hy => ?_)
  by_cases ya : y ∈ A
  · exact a.isClique xa ya (by rintro rfl; contradiction)
  exact n _ (mem_sdiff.mpr ⟨hy,ya⟩)

omit [Fintype V] [DecidableRel G.Adj] in
theorem cross_pairs (f : G.CliqueFree 7) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (l : 2 ≤ (A \ B).card) :
    ∃ p ∈ A \ B, ∃ r ∈ A \ B, ∃ q ∈ B \ A, ∃ s ∈ B \ A,
      p ≠ r ∧ q ≠ s ∧ ¬ G.Adj p q ∧ ¬ G.Adj r s := by
  obtain ⟨p,hp,r,hr,ne⟩ := one_lt_card.mp l
  obtain ⟨q,hq,n⟩ := miss_cross f a b p hp
  obtain ⟨s,hs,m⟩ := miss_cross f a b r hr
  by_cases dif : q ≠ s
  · exact ⟨p,hp,r,hr,q,hq,s,hs,ne,dif,n,m⟩
  have h := card_sdiff_add_card_inter B A
  rw [inter_comm] at h
  have := card_sdiff_add_card_inter A B
  have := a.card_eq
  have := b.card_eq
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((B \ A).erase q).card by
    rw [card_erase_of_mem hq]; omega)
  obtain ⟨wq,ww⟩ := mem_erase.mp hw
  obtain ⟨t,ht,d⟩ := miss_cross f b a w ww
  by_cases e : p = t
  · subst t
    exact ⟨p,hp,r,hr,w,ww,s,hs,ne,by grind,fun h => d h.symm,m⟩
  exact ⟨p,hp,t,ht,q,hq,w,ww,e,wq.symm,n,fun h => d h.symm⟩

theorem Minimum.overlap (g : Minimum G) (f : G.CliqueFree 7) : Overlap G := by
  intro A B a b h
  let F := A ∩ B
  let U := A ∪ B
  have full : ∀ v ∈ F, ∀ u ∈ U, u ≠ v → G.Adj v u := by
    intro v hv u hu ne
    obtain ⟨va,vb⟩ := mem_inter.mp hv
    exact (mem_union.mp hu).elim (fun ua => a.isClique va ua ne.symm)
      (fun ub => b.isClique vb ub ne.symm)
  have fs : F ⊆ U := inter_subset_left.trans subset_union_left
  obtain ⟨v,va,vb⟩ := not_disjoint_iff.mp h
  have hv : v ∈ F := mem_inter.mpr ⟨va,vb⟩
  have e := (le_degIn_of_subset (G := G) (v := v) (erase_subset v U)
    (fun u hu => full v hv u (mem_erase.mp hu).2 (mem_erase.mp hu).1)).trans
      ((degIn_le_degree _ _).trans (g.degree_le v))
  rw [card_erase_of_mem (fs hv)] at e
  have c : U.card + F.card = A.card + B.card := card_union_add_card_inter ..
  rw [a.card_eq,b.card_eq] at c
  change 5 ≤ F.card
  by_contra! l
  have split : (A \ B).card + F.card = 6 :=
    (card_sdiff_add_card_inter A B).trans a.card_eq
  obtain ⟨p,hp,r,hr,q,hq,s,hs,pr,qs,n,m⟩ := cross_pairs f a b (by omega)
  have u : A \ B ⊆ U \ F := by intro x; simp [U,F]; tauto
  have w : B \ A ⊆ U \ F := by intro x; simp [U,F]; tauto
  have ne : ∀ x ∈ A \ B, ∀ y ∈ B \ A, x ≠ y := by
    rintro x hx _ hy rfl
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  refine forbid g f fs (by omega) ?_ ?_ (u hp) (w hq) (u hr) (w hs) n m
    (ne _ hp _ hq) pr (ne _ hp _ hs) (ne _ hr _ hq) qs (ne _ hr _ hs)
  · intro x hx
    rcases mem_union.mp hx with ha|hb
    · exact le_trans (show 5 ≤ degIn G A x by have := clique_deg a ha; omega)
        (degIn_mono subset_union_left _)
    · exact le_trans (show 5 ≤ degIn G B x by have := clique_deg b hb; omega)
        (degIn_mono subset_union_right _)
  · intro x hx y hy
    exact full x hx y (mem_sdiff.mp hy).1 (by rintro rfl; exact (mem_sdiff.mp hy).2 hx)

end BK9.Reverse
